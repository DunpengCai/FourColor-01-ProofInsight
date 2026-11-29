[CmdletBinding()]
param(
    [Parameter(Mandatory)][string] $Results,
    [Parameter(Mandatory)][ValidatePattern('^[0-9a-f]{40}$')][string] $SourceCommit,
    [switch] $SkipCacheFetch,
    [string] $PythonExecutable = $(if (Test-Path (Join-Path $env:LOCALAPPDATA "LightScience/venv/Scripts/python.exe")) {
        Join-Path $env:LOCALAPPDATA "LightScience/venv/Scripts/python.exe"
    } else { "python" })
)
$ErrorActionPreference = 'Stop'
. (Join-Path $PSScriptRoot 'BuildLock.ps1')
. (Join-Path $PSScriptRoot 'NativeLog.ps1')
$root = Split-Path -Parent $PSScriptRoot
$Results = $ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($Results)
if (Test-Path -LiteralPath $Results) { throw "Results directory must be new: $Results" }
$null = New-Item -ItemType Directory -Path $Results
$invocation = Join-Path $Results 'verify.log'
$project = Get-Content -LiteralPath (Join-Path $root 'theorem-manifest.json') -Raw | ConvertFrom-Json
$allowed = @('propext', 'Classical.choice', 'Quot.sound')
$theorems = @($project.theorems)
$roots = @($theorems.name)
if ($roots.Count -eq 0 -or @($roots | Sort-Object -Unique).Count -ne $roots.Count) { throw 'Invalid theorem manifest.' }
$axSrc = Join-Path $Results 'DeclarationAudit.lean'
$leanLines = @("import $($project.library)")
foreach ($name in $roots) {
    if ($name -cnotmatch '^[A-Za-z][A-Za-z0-9_.]*$') { throw "Invalid declaration name $name" }
    $leanLines += @("set_option pp.universes true in","set_option pp.explicit true in","#check @$name", "#print axioms $name")
}
Set-Content -LiteralPath $axSrc -Encoding utf8 -Value $leanLines
$graphPath = Join-Path $Results 'proof-dependencies.ndjson'
$axPath = Join-Path $Results 'declaration-audit.ndjson'
$metadata = [ordered]@{
    source_commit=$SourceCommit
    started=(Get-Date -Format o)
    toolchain=(Get-Content -LiteralPath (Join-Path $root 'lean-toolchain') -Raw).Trim()
    pins=(Get-Content -LiteralPath (Join-Path $root 'lake-manifest.json') -Raw | ConvertFrom-Json).packages
    operating_system=[Environment]::OSVersion.VersionString
    processors=[Environment]::ProcessorCount
    powershell=$PSVersionTable.PSVersion.ToString()
    cache_method=$(if ($SkipCacheFetch) { 'Caller supplied pinned base packages' } else { 'Pinned mathlib cache tool and its official storage/local archive cache' })
    build_targets=@($project.targets)
}
Push-Location -LiteralPath $root
try {
    @("SourceCommit=$SourceCommit", "LeanToolchain=$($metadata.toolchain)") |
        Set-Content -LiteralPath $invocation -Encoding utf8
    if (Test-Path -LiteralPath (Join-Path $root '.git')) {
        $headPath = Join-Path $Results 'verified-head.txt'
        $statusPath = Join-Path $Results 'verified-worktree-status.txt'
        Invoke-ResearchNative git @('rev-parse','HEAD') $invocation $headPath
        Invoke-ResearchNative git @('status','--porcelain','--untracked-files=all') $invocation $statusPath
        if ((Get-Content -LiteralPath $headPath -Raw).Trim() -cne $SourceCommit -or
            (Get-Item -LiteralPath $statusPath).Length -ne 0) {
            throw 'The named Git commit must be checked out in a clean worktree.'
        }
        $metadata['source_binding'] = 'clean-git-worktree'
    } else {
        $metadata['source_binding'] = 'standalone-source'
    }
    $vendor=Get-Content -LiteralPath 'reports/production-vendor-scope.json' -Raw | ConvertFrom-Json
    foreach($entry in @($vendor.lean_sources) + @($vendor.certificate_input_wrappers)){
        $relative=if($entry.module){"upstream/fourcolor/$($entry.path)"}else{$entry.path}
        if((Get-FileHash -LiteralPath $relative -Algorithm SHA256).Hash.ToLowerInvariant() -cne $entry.sha256){
            throw "Pinned production input differs: $relative"
        }
    }
    $regenerated=Join-Path $Results 'ProductionGenerator.regenerated.lean'
    Invoke-ResearchNative $PythonExecutable @('-X','utf8','scripts/generate_production.py','generator',
        'upstream/fourcolor/FourColor/Engine/Gen.lean',$regenerated) $invocation
    if((Get-FileHash -LiteralPath $regenerated).Hash -cne
        (Get-FileHash -LiteralPath 'FourColorInsight/ProductionGenerator.lean').Hash){
        throw 'The checked-in production adapter differs from deterministic regeneration.'
    }
    . {
        Invoke-FourColorBuildLock {
            Invoke-ResearchNative lake @('--version') $invocation
            Invoke-ResearchNative lake @('env','lean','--version') $invocation
            if (!$SkipCacheFetch) {
                Invoke-ResearchNative lake (@('exe','cache','get') + @($project.cacheModules)) $invocation
            }
            Invoke-ResearchNative lake (@('build') + @($project.targets)) $invocation
            Invoke-ResearchNative lake @('env','lean','--json',$axSrc) $invocation $axPath
            Invoke-ResearchNative lake (@('env','lean','--run','scripts/DependencyGraph.lean',$graphPath) + $roots) $invocation
            foreach ($module in @($project.replayModules)) {
                Invoke-ResearchNative lake @('env','leanchecker','--verbose',$module) $invocation
            }
            Invoke-ResearchNative lake @('env','lean','scripts/Contract-Stats.lean') $invocation (Join-Path $Results 'production-space.csv')
            if ($project.runExperiment) {
                Invoke-ResearchNative lake @('env','lean','--run','scripts/Experiment.lean') $invocation (Join-Path $Results 'experiment.txt')
            }
        }
    } | Tee-Object -FilePath (Join-Path $Results 'build-lock.log') | Out-Host
    $infos = foreach ($line in Get-Content -LiteralPath $axPath -Encoding utf8) {
        $message = $line | ConvertFrom-Json -ErrorAction Stop
        if ($message.data -isnot [string] -or $message.severity -cnotin @('information','warning','error') -or $message.severity -ceq 'error') {
            throw "Invalid Lean diagnostic: $line"
        }
        if ($message.severity -ceq 'information') { $message.data.Trim() }
    }
    $audit = foreach ($name in $roots) {
        $prefix = [regex]::Escape($name)
        $axiomRegex = "^'$prefix' (?:does not depend on any axioms|depends on axioms:\s*\[(?<list>[^\]]*)\])$"
        $lines = @($infos | Where-Object { $_ -cmatch $axiomRegex })
        if ($lines.Count -ne 1) { throw "Missing or duplicate axiom row for $name" }
        $listed = [regex]::Match($lines[0],$axiomRegex).Groups['list'].Value
        $axioms = if ($listed.Trim()) { $listed.Split(',').Trim() }
        foreach ($atom in $axioms) {
            if ($atom -cnotin $allowed -or @($axioms | Where-Object { $_ -ceq $atom }).Count -ne 1) {
                throw "Forbidden or duplicated axiom '$atom' for $name"
            }
        }
        $signatures = @($infos | Where-Object { $_ -cmatch "^@?$prefix(?=[\s.{:(])" })
        if ($signatures.Count -ne 1) { throw "Missing or duplicated signature for $name" }
        [ordered]@{name=$name; axioms=@($axioms); signature=$signatures[0]}
    }
    $rows = @(Get-Content -LiteralPath $graphPath -Encoding utf8 | ForEach-Object { $_ | ConvertFrom-Json -ErrorAction Stop })
    if ($rows.Count -le 2 -or $rows[0].event -cne 'header' -or $rows[-1].event -cne 'end' -or
        $rows[0].importLevel -cne 'private' -or ($rows[0].roots -join ',') -cne ($roots -join ',')) {
        throw 'Incomplete private dependency transcript.'
    }
    $index = [Collections.Generic.Dictionary[string,object]]::new([StringComparer]::Ordinal)
    $edgeCount = 0
    foreach ($row in $rows[1..($rows.Count - 2)]) {
        if ($row.event -cne 'declaration' -or [string]::IsNullOrEmpty($row.name) -or [string]::IsNullOrEmpty($row.module) -or
            $row.kind -cnotin @('axiom','definition','theorem','opaque','quotient','inductive','constructor','recursor')) {
            throw 'Invalid dependency row.'
        }
        if ($row.kind -ceq 'axiom' -and $row.name -cnotin $allowed) { throw "Forbidden transitive axiom: $($row.name)" }
        if ($project.forbiddenModules -and $row.module -cmatch $project.forbiddenModules) {
            throw "Forbidden source module: $($row.module)"
        }
        if ($project.forbiddenDeclarations -and $row.name -cmatch $project.forbiddenDeclarations) {
            throw "Forbidden source declaration: $($row.name)"
        }
        $index.Add($row.name,$row)
        $edgeCount += @($row.references).Count
    }
    if ($index.Count -ne $rows[-1].declarations -or $edgeCount -ne $rows[-1].edges) { throw 'Dependency counts disagree.' }
    foreach ($name in $roots) {
        if (!$index.ContainsKey($name)) { throw "Dependency root is absent: $name" }
        $todo = [Collections.Generic.Stack[string]]::new()
        $visited = [Collections.Generic.HashSet[string]]::new([StringComparer]::Ordinal)
        $foundAxioms = [Collections.Generic.HashSet[string]]::new([StringComparer]::Ordinal)
        $todo.Push($name)
        while ($todo.Count) {
            $next = $todo.Pop()
            if (!$visited.Add($next)) { continue }
            if (!$index.ContainsKey($next)) { throw "Unresolved dependency: $next" }
            $node = $index[$next]
            if ($node.kind -ceq 'axiom') { $null = $foundAxioms.Add($next) }
            foreach ($reference in $node.references) { $todo.Push($reference) }
        }
        $printed = @($audit | Where-Object { $_.name -ceq $name })[0].axioms
        if (!$foundAxioms.SetEquals([string[]]$printed)) { throw "Dependency and axiom output disagree for $name" }
    }
    $productionFixtures = @('Cf001','Cf009','Cf511')
    $productionWork = "$Results-production-work"
    $benchmarkArgs = @{
        LakeRoot=$root
        FixtureRoot=(Join-Path $root 'benchmarks/upstream-fixtures')
        OutputDirectory=$productionWork
        Fixtures=$productionFixtures
        Trials=3
    }
    & (Join-Path $PSScriptRoot 'Measure-Certificates.ps1') @benchmarkArgs
    $measures=@(Import-Csv -LiteralPath (Join-Path $productionWork 'summary.csv'))
    if ($measures.Count -ne 2 * $productionFixtures.Count) { throw 'Incomplete paired production benchmark.' }
    foreach ($fixture in $productionFixtures) {
        $baseline=@($measures | Where-Object { $_.fixture -ceq $fixture -and $_.mode -ceq 'baseline' })
        $candidate=@($measures | Where-Object { $_.fixture -ceq $fixture -and $_.mode -ceq 'candidate' })
        if ($baseline.Count -ne 1 -or $candidate.Count -ne 1 -or
            $baseline[0].successfulTrials -ne 3 -or $candidate[0].successfulTrials -ne 3 -or
            $baseline[0].finalLemma -cne 'FourColor.Engine.checkFinal_eq_checkFinalB' -or
            $candidate[0].finalLemma -cne 'FourColorInsight.checkFinal_of_checkFinalHalfB') {
            throw "Missing verified production cases for $fixture."
        }
        foreach ($field in 'ring','rounds','checkpoints','checkpointBytes') {
            if($baseline[0].$field -cne $candidate[0].$field){
                throw "Unexpected $field divergence for $fixture."
            }
        }
    }
    $benchEvidence = Join-Path $Results 'production-benchmark'
    $null=New-Item -Path $benchEvidence -ItemType Directory
    foreach($file in Get-ChildItem -LiteralPath $productionWork -Recurse -File){
        if ($file.Extension -cnotin @('.lean','.json','.jsonl','.csv','.log','.txt')) {continue}
        $path=$file.FullName.Substring($productionWork.Length+1)
        $dest=Join-Path $benchEvidence $path
        $null=New-Item -Path (Split-Path -Parent $dest) -ItemType Directory -Force
        Copy-Item -LiteralPath $file.FullName -Destination $dest
    }
    $space=@(Import-Csv -LiteralPath (Join-Path $Results 'production-space.csv'))
    if (($space.configuration -join ',') -cne ($productionFixtures -join ',')) {
        throw 'Unexpected production bit-count fixtures.'
    }
    foreach($row in $space){
        $gap=2*[int]$row.half_contract_representatives-[int]$row.full_contract_traces
        if($gap -lt 0 -or $gap -gt 1 -or $row.full_grade_tests -ne $row.half_grade_tests){
            throw "Invalid compact production count for $($row.configuration)."
        }
    }
    $metadata['production_benchmark'] = $measures
    $metadata['production_space'] = $space
    $metadata['finished'] = Get-Date -Format o
    $metadata['verification_status'] = 'pass'
    $metadata['replay_scope'] = 'Named endpoint modules; imported modules trusted by the supplemental replayer'
    $metadata['dependency_declarations'] = $index.Count
    $metadata['dependency_edges'] = $edgeCount
    $metadata['audit'] = @($audit)
    $metadata | ConvertTo-Json -Depth 12 | Set-Content -LiteralPath (Join-Path $Results 'verification.json') -Encoding utf8
    'Verification=PASS' | Tee-Object -FilePath $invocation -Append
}
catch {
    "Verification=FAIL $($_.Exception.Message)" | Tee-Object -FilePath $invocation -Append | Out-Host
    throw
}
finally { Pop-Location }
