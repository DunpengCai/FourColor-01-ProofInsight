[CmdletBinding()]
param(
    [Parameter(Mandatory)] [ValidatePattern('^[0-9a-f]{40}$')] [string] $SourceCommit,
    [Parameter(Mandatory)] [string] $VerificationResults,
    [Parameter(Mandatory)] [string] $PaperResults,
    [Parameter(Mandatory)] [string] $Destination
)
$ErrorActionPreference = 'Stop'
. (Join-Path $PSScriptRoot 'NativeLog.ps1')
$root = Split-Path -Parent $PSScriptRoot
$VerificationResults = (Resolve-Path -LiteralPath $VerificationResults).Path
$PaperResults = (Resolve-Path -LiteralPath $PaperResults).Path
$Destination = $ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($Destination)
if (Test-Path -LiteralPath $Destination) { throw 'Package output directory already exists.' }
$visual = Join-Path $PaperResults 'visual-review.txt'
$verification = Get-Content -LiteralPath (Join-Path $VerificationResults 'verification.json') -Raw | ConvertFrom-Json
$review = Get-Content -LiteralPath $visual -Raw
if ($verification.source_commit -cne $SourceCommit -or $verification.verification_status -cne 'pass' -or
    $verification.source_binding -cne 'clean-git-worktree' -or
    $review -cnotmatch '^Page review: PASS\b' -or !$review.Contains($SourceCommit)) { throw 'Release gates are incomplete.' }
$pdf = Join-Path $PaperResults 'paper.pdf'
$hash = (Get-FileHash -LiteralPath $pdf -Algorithm SHA256).Hash
if (!$review.Contains($hash)) { throw 'The visual review must include the computed PDF SHA-256.' }
$config = Get-Content -LiteralPath (Join-Path $root 'theorem-manifest.json') -Raw | ConvertFrom-Json
$stem = $config.repo
$null = New-Item -ItemType Directory -Path $Destination
$stage = New-Item -ItemType Directory -Path (Join-Path $Destination 'staging')
$log = Join-Path $Destination 'package.log'
$report = Join-Path $Destination "$stem-verification.md"
$source = Join-Path $Destination "$stem-source.zip"
Push-Location -LiteralPath $root
try {
    $archive = Join-Path $stage.FullName '.tracked.zip'
    Invoke-ResearchNative git @('-c','core.autocrlf=false','archive','--format=zip','--prefix=source/',"--output=$archive",$SourceCommit) $log
    Expand-Archive -LiteralPath $archive -DestinationPath $stage.FullName
    $generated = New-Item -ItemType Directory -Path (Join-Path $stage.FullName 'generated')
    foreach ($fn in 'verification.json','declaration-audit.ndjson','proof-dependencies.ndjson','production-space.csv') {
        Copy-Item -LiteralPath (Join-Path $VerificationResults $fn) -Destination $generated.FullName
    }
    $lines = @(
        "# $stem verification",
        '',
        '**VERIFIED_SIMPLIFICATION of the final coverage check for the selected production certificates.**',
        '',
        "Verified source commit: $SourceCommit",
        '',
        'Status: clean Lean build and strict axiom and transitive dependency audits passed.',
        '',
        "Lean toolchain: $($verification.toolchain)",
        "Build targets: $($verification.build_targets -join ', ')",
        "Base dependency cache: $($verification.cache_method)",
        "Supplemental checking: $($verification.replay_scope)",
        "Declaration graph: $($verification.dependency_declarations) declarations and $($verification.dependency_edges) edges.",
        "Paper SHA-256: $hash",
        '',
        '## Published declarations and axiom sets',
        ''
    )
    $production=@($verification.production_benchmark)
    if($production.Count -ne 6){throw 'Expected all six production benchmark rows.'}
    Copy-Item -LiteralPath (Join-Path $VerificationResults 'production-benchmark/summary.csv') -Destination (Join-Path $generated.FullName 'production-summary.csv')
    $section=@(
        '## Paired actual certificate runs',
        '',
        'Three alternating trials per arm. The Lean fixture verifies the final proof path and checks the axioms of the emitted C-reducibility theorem.',
        '',
        '| Configuration | Arm | Rounds | Checkpoint bytes | OLean bytes | Median final kernel ms | Median whole Lean ms | Median peak MiB |',
        '| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |'
    )
    $sectionSpace=@(
        '',
        '| Configuration | Full layout slots | Compact layout slots | Actual contract traces | Checked representatives | Grade comparisons each |',
        '| --- | ---: | ---: | ---: | ---: | ---: |'
    )
    foreach($row in $verification.production_space) {
        $sectionSpace += "| $($row.configuration) | $($row.full_layout_slots) | $($row.half_layout_slots) | $($row.full_contract_traces) | $($row.half_contract_representatives) | $($row.full_grade_tests) |"
    }
    foreach($row in $production){
        $mib=[Math]::Round(([double]$row.medianPeakLeanWorkingSetBytes)/1MB,1)
        $section += "| $($row.fixture) | $($row.mode) | $($row.rounds) | $($row.checkpointBytes) | $($row.oleanBytes) | $($row.medianFinalKernelMs) | $($row.medianWallMs) | $mib |"
    }
    $section+=$sectionSpace
    $section+=@('','Peak memory is Windows process peak working set for the direct Lean invocation. The wall and memory figures include the identical fixture-audit code in both arms. Final phase timings are emitted by the generator. Runtime and working-set changes are specific to the sampled configurations.','')
    $insert=[Array]::IndexOf($lines,'## Published declarations and axiom sets')
    if($insert -lt 0){throw 'Declaration heading missing.'}
    $lines=@($lines[0..($insert-1)]) + $section + @($lines[$insert..($lines.Count-1)])
    foreach ($row in $verification.audit) {
        $listed = if (@($row.axioms).Count) { $row.axioms -join ', ' } else { 'none' }
        $lines += "- $($row.name) — $listed"
    }
    $lines += @('','## Full Lean signatures','')
    foreach ($row in $verification.audit) {
        $lines += (($row.signature -split '\r?\n') | ForEach-Object { "    $_" })
        $lines += ''
    }
    $lines += @('## Layout check','',$review)
    $lines | Set-Content -LiteralPath $report -Encoding utf8
    Copy-Item -LiteralPath $report -Destination $generated.FullName
    Copy-Item -LiteralPath $pdf -Destination (Join-Path $Destination "$stem-paper.pdf")
    $packFiles = @(Get-ChildItem -LiteralPath (Join-Path $stage.FullName 'source'),$generated.FullName -Recurse -File)
    $manifest = @($packFiles | Sort-Object FullName | ForEach-Object {
        [ordered]@{
            path=$_.FullName.Substring($stage.FullName.Length+1).Replace('\','/')
            sha256=(Get-FileHash -LiteralPath $_.FullName -Algorithm SHA256).Hash.ToLowerInvariant()
            bytes=$_.Length
        }
    })
    $manifest | ConvertTo-Json -Depth 4 | Set-Content -LiteralPath (Join-Path $generated.FullName 'source-and-generated-manifest.json') -Encoding utf8
    [IO.Compression.ZipFile]::CreateFromDirectory(
        (Join-Path $stage.FullName 'source'),
        $source, [IO.Compression.CompressionLevel]::Optimal, $true)
    $zip = [IO.Compression.ZipFile]::Open($source,[IO.Compression.ZipArchiveMode]::Update)
    try {
        foreach ($file in Get-ChildItem -LiteralPath $generated.FullName -File) {
            $null = [IO.Compression.ZipFileExtensions]::CreateEntryFromFile($zip,$file.FullName,"generated/$($file.Name)")
        }
    } finally { $zip.Dispose() }
    $logDir = New-Item -ItemType Directory -Path (Join-Path $stage.FullName 'logs')
    Copy-Item -LiteralPath $VerificationResults -Destination (Join-Path $logDir.FullName 'lean') -Recurse
    Get-ChildItem -LiteralPath $PaperResults -File | Where-Object { $_.Extension -in @('.txt','.log','.json') } |
        Copy-Item -Destination $logDir.FullName
    Copy-Item -LiteralPath $log -Destination $logDir.FullName
    [IO.Compression.ZipFile]::CreateFromDirectory($logDir.FullName,(Join-Path $Destination "$stem-logs.zip"))
    Get-ChildItem -LiteralPath $Destination -Filter "$stem-*" -File | Sort-Object Name | ForEach-Object {
        "$((Get-FileHash -LiteralPath $_.FullName -Algorithm SHA256).Hash.ToLowerInvariant())  $($_.Name)"
    } | Set-Content -LiteralPath (Join-Path $Destination 'SHA256SUMS.txt') -Encoding utf8
}
finally { Pop-Location }
