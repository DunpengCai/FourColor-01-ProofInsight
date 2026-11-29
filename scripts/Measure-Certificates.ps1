[CmdletBinding(DefaultParameterSetName = 'Measure')]
param(
    [Parameter(Mandatory, ParameterSetName = 'Measure')] [string] $LakeRoot,
    [Parameter(Mandatory, ParameterSetName = 'Measure')] [string] $FixtureRoot,
    [Parameter(Mandatory, ParameterSetName = 'Measure')] [string] $OutputDirectory,
    [Parameter(ParameterSetName = 'Measure')] [string] $CandidateLakeRoot,
    [Parameter(ParameterSetName = 'Measure')] [string] $LockScript,
    [Parameter(ParameterSetName = 'Measure')] [string[]] $LeanPathPrefix = @(),
    [Parameter(ParameterSetName = 'Measure')] [string[]] $Fixtures = @('Cf001', 'Cf009'),
    [Parameter(ParameterSetName = 'Measure')] [ValidateRange(2, 30)] [int] $Trials = 4,
    [Parameter(ParameterSetName = 'Measure')] [ValidateRange(1, 86400)] [int] $TimeoutSeconds = 2400,
    [Parameter(ParameterSetName = 'Measure')] [ValidateRange(20, 1000)] [int] $MemorySampleMilliseconds = 50,
    [Parameter(Mandatory, ParameterSetName = 'Parse')] [string] $ParseLog,
    [Parameter(Mandatory, ParameterSetName = 'Parse')] [string] $ParseConfiguration,
    [Parameter(Mandatory, ParameterSetName = 'Capture')] [switch] $CaptureLakeEnvironment
)

$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false

function Read-CertificateLog {
    param([string] $Text, [string] $Configuration, [switch] $PermitNoTiming)

    $name = [regex]::Escape($Configuration)
    $prefix = "(?m)^(?:info:[^\r\n]*?:\s+)?(?:FourColor\.)?$name"
    $details = [regex]::Matches($Text, "$($prefix):\s+ring (?<ring>\d+), (?<rounds>\d+) rounds, (?<steps>\d+) checkpoint steps of ≤ (?<limit>\d+) rounds, (?<count>\d+) checkpoints \((?<bytes>\d+) bytes\)")
    if ($details.Count -ne 1) { throw "Expected one metadata line for $Configuration, found $($details.Count)." }
    $metadata = $details[0].Groups
    $timing = [regex]::Matches($Text, "$($prefix):\s+native (?<native>\d+) ms; kernel \(ms\):(?<phases>[^\r\n]*)")
    if ($timing.Count -ne 1 -and !($PermitNoTiming -and $timing.Count -eq 0)) {
        throw "Expected one verbose timing line for $Configuration, found $($timing.Count)."
    }
    $phases = [ordered]@{}
    $native = $null
    if ($timing.Count -eq 1) {
        $native = [long]$timing[0].Groups['native'].Value
        $phaseText = $timing[0].Groups['phases'].Value.Trim()
        if ($phaseText -notmatch '^(?:\w+ \d+)(?: \w+ \d+)*$') { throw "Invalid kernel timing data for $Configuration." }
        foreach ($value in [regex]::Matches($phaseText, '(?<phase>\w+) (?<time>\d+)')) {
            $phase = $value.Groups['phase'].Value
            if ($phases.Contains($phase)) { throw "Duplicate phase $phase for $Configuration." }
            $phases[$phase] = [long]$value.Groups['time'].Value
        }
        foreach ($phase in 'ctr', 'init', 'final', 'reducible') {
            if (!$phases.Contains($phase)) { throw "Missing phase $phase for $Configuration." }
        }
        $stepNames = @($phases.Keys | Where-Object { $_ -match '^step\d+$' })
        if ($stepNames.Count -ne [int]$metadata['steps'].Value) {
            throw "Checkpoint timing and step counts differ for $Configuration."
        }
    }
    $mode = [regex]::Matches($Text, "$($prefix):\s+final coverage mode (?<mode>full|half)\s*$")
    if ($mode.Count -gt 1 -or (!$PermitNoTiming -and $mode.Count -ne 1)) {
        throw "Expected one explicit final coverage mode for $Configuration."
    }
    $path = [regex]::Matches($Text, "$($prefix):[ \t]+certificate proof path full=(?<full>true|false) half=(?<half>true|false) uses_final=(?<final>true|false)(?:[ \t]+lemma=(?<lemma>[\w.]+))?[ \t]*\r?$")
    if ($path.Count -gt 1 -or (!$PermitNoTiming -and $path.Count -ne 1)) {
        throw "Expected one certificate proof path for $Configuration."
    }
    $proofPath = $null
    if ($path.Count) {
        $flags = $path[0].Groups
        $proofPath = [ordered]@{
            full = $flags['full'].Value -ceq 'true'
            half = $flags['half'].Value -ceq 'true'
            usesFinal = $flags['final'].Value -ceq 'true'
            finalLemma = $flags['lemma'].Value
        }
        if ($proofPath.full -eq $proofPath.half -or !$proofPath.usesFinal) {
            throw "Unexpected direct proof path for $Configuration."
        }
        $fullLemma = 'FourColor.Engine.checkFinal_eq_checkFinalB'
        $halfLemmas = @('FourColorInsight.checkFinal_eq_checkFinalHalfB', 'FourColorInsight.checkFinal_of_checkFinalHalfB')
        if (!$proofPath.finalLemma) {
            if (!$PermitNoTiming) { throw "Missing exact final proof lemma for $Configuration." }
            $proofPath.finalLemma = $null
        } elseif (($proofPath.full -and $proofPath.finalLemma -cne $fullLemma) -or
            ($proofPath.half -and $proofPath.finalLemma -cnotin $halfLemmas)) {
            throw "Unexpected exact final proof lemma '$($proofPath.finalLemma)' for $Configuration."
        }
    }
    $axiomPrefix = "(?m)^(?:info:[^\r\n]*?:[ \t]+)?'FourColor\.$($name)_reducible'"
    $axiomLines = [regex]::Matches($Text, "$($axiomPrefix)[ \t]+(?:does not depend on any axioms|depends on axioms:[ \t]+\[(?<list>[^\]\r\n]*)\])[ \t]*\r?$")
    if ($axiomLines.Count -gt 1 -or (!$PermitNoTiming -and $axiomLines.Count -ne 1)) {
        throw "Expected one transitive axiom audit for $Configuration."
    }
    $axioms = @()
    if ($axiomLines.Count) {
        $listed = $axiomLines[0].Groups['list'].Value.Trim()
        if ($listed) { $axioms = @($listed.Split(',') | ForEach-Object { $_.Trim() }) }
        foreach ($axiom in $axioms) {
            if ($axiom -cnotin @('propext', 'Classical.choice', 'Quot.sound') -or @($axioms | Where-Object { $_ -ceq $axiom }).Count -ne 1) {
                throw "Forbidden or duplicate axiom '$axiom' for $Configuration."
            }
        }
    }

    return [pscustomobject][ordered]@{
        ring = [int]$metadata['ring'].Value
        rounds = [int]$metadata['rounds'].Value
        checkpointSteps = [int]$metadata['steps'].Value
        roundsPerCheckpoint = [int]$metadata['limit'].Value
        checkpoints = [int]$metadata['count'].Value
        checkpointBytes = [long]$metadata['bytes'].Value
        finalCoverageMode = if ($mode.Count) { $mode[0].Groups['mode'].Value } else { $null }
        proofPath = $proofPath
        axioms = $axioms
        nativeMs = $native
        kernelPhaseMs = $phases
        coverageMessages = @([regex]::Matches($Text, "$($prefix):\s+(?:proof-insight )?coverage\b[^\r\n]*") |
            ForEach-Object { $_.Value })
    }
}

if ($PSCmdlet.ParameterSetName -eq 'Parse') {
    Read-CertificateLog -Text (Get-Content -LiteralPath $ParseLog -Raw -Encoding utf8) -Configuration $ParseConfiguration -PermitNoTiming |
        ConvertTo-Json -Depth 8
    return
}

if ($PSCmdlet.ParameterSetName -eq 'Capture') {
    $variables = [ordered]@{}
    foreach ($name in 'PATH', 'LEAN_PATH', 'LEAN_SRC_PATH', 'LEAN_SYSROOT', 'LAKE_HOME') {
        $variables[$name] = [Environment]::GetEnvironmentVariable($name)
    }
    $variables | ConvertTo-Json -Compress
    return
}

if (!$IsWindows) { throw 'Windows is required to capture Lean peak working set.' }

$root = (Resolve-Path -LiteralPath $LakeRoot).Path
$fixtureSources = (Resolve-Path -LiteralPath $FixtureRoot).Path
$candidateRoot = if ($CandidateLakeRoot) { (Resolve-Path -LiteralPath $CandidateLakeRoot).Path } else { $root }
$results = $ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($OutputDirectory)
if (Test-Path -LiteralPath $results) { throw "Choose a new benchmark directory: $results" }

$extraLeanPaths = @($LeanPathPrefix | Where-Object { $_ } | ForEach-Object { (Resolve-Path -LiteralPath $_).Path })

$lockFile = if ($LockScript) { (Resolve-Path -LiteralPath $LockScript).Path } else { Join-Path $root 'scripts/BuildLock.ps1' }
. $lockFile
$null = Get-Command Invoke-FourColorBuildLock -CommandType Function -ErrorAction Stop
$lake = (Get-Command lake -CommandType Application -ErrorAction Stop | Select-Object -First 1).Source
$shell = (Get-Process -Id $PID).Path
$null = New-Item -Path $results -ItemType Directory -Force
$setupLog = Join-Path $results 'setup.jsonl'
$trialsLog = Join-Path $results 'trials.jsonl'
$fixtureDir = (New-Item -Path (Join-Path $results 'fixtures') -ItemType Directory).FullName

function Invoke-SetupCommand {
    param([string] $Executable, [string[]] $CommandArguments, [string] $WorkingDirectory, [switch] $HideOutput)

    $started = [DateTimeOffset]::UtcNow
    Push-Location -LiteralPath $WorkingDirectory
    try {
        $output = @(& $Executable @CommandArguments 2>&1 | ForEach-Object { "$_" })
        $code = $LASTEXITCODE
    }
    finally { Pop-Location }
    [ordered]@{
        executable = $Executable
        args = $CommandArguments
        workingDirectory = $WorkingDirectory
        started = $started.ToString('o')
        ended = [DateTimeOffset]::UtcNow.ToString('o')
        exitCode = $code
        output = if ($HideOutput) { '<environment capture>' } else { $output }
    } | ConvertTo-Json -Depth 8 -Compress | Add-Content -LiteralPath $setupLog -Encoding utf8NoBOM
    if ($code -ne 0) { throw "Benchmark setup failed ($code). See $setupLog." }
    return ($output -join [Environment]::NewLine)
}

function Resolve-LakeEnvironment {
    param([string] $WorkingDirectory)

    $prefix = (Invoke-SetupCommand $lake @('env', 'lean', '--print-prefix') $WorkingDirectory).Trim()
    $lean = (Resolve-Path -LiteralPath (Join-Path $prefix 'bin/lean.exe')).Path
    $environment = Invoke-SetupCommand $lake @('env', $shell, '-NoProfile', '-NonInteractive', '-File', $PSCommandPath,
        '-CaptureLakeEnvironment') $WorkingDirectory -HideOutput | ConvertFrom-Json -AsHashtable
    if (!$environment['LEAN_PATH']) { throw "Lake did not supply LEAN_PATH for $WorkingDirectory." }
    if ($extraLeanPaths.Count) {
        $environment['LEAN_PATH'] = ($extraLeanPaths + @($environment['LEAN_PATH'])) -join [IO.Path]::PathSeparator
    }
    $leanVersion = (Invoke-SetupCommand $lean @('--version') $WorkingDirectory).Trim()
    $manifestFile = Join-Path $WorkingDirectory 'lake-manifest.json'
    $manifestHash = if (Test-Path -LiteralPath $manifestFile -PathType Leaf) {
        (Get-FileHash -LiteralPath $manifestFile).Hash.ToLowerInvariant()
    }
    return [pscustomobject][ordered]@{
        root = $WorkingDirectory
        executable = $lean
        version = $leanVersion
        manifestSha256 = $manifestHash
        commandEnvironment = $environment
    }
}

function New-BenchmarkFixture {
    param([string] $Name)

    if ($Name -cnotmatch '^Cf\d{3}$') { throw "Expected a pinned fixture CfNNN, got $Name." }
    $configuration = $Name.ToLowerInvariant()
    $path = (Resolve-Path -LiteralPath (Join-Path $fixtureSources "$Name.lean")).Path
    $original = Get-Content -LiteralPath $path -Raw -Encoding utf8
    $entry = "(?m)^#engine_certify[ \t]+$configuration(?=[ \t(\r\n]|$)"
    if ([regex]::Matches($original, $entry).Count -ne 1 -or $original -notmatch '(?m)^import FourColor\.CfReducible\b') {
        throw "Unexpected pinned certificate wrapper structure at $path."
    }
    $instrumented = $original.Replace('import FourColor.CfReducible', "import FourColor.CfReducible$([Environment]::NewLine)import FourColorInsight.ProductionGenerator$([Environment]::NewLine)import Lean.Util.FoldConsts")
    $instrumented = ([regex]::new($entry)).Replace($instrumented, "#engine_certify_with_final $configuration", 1)
    $instrumented += [Environment]::NewLine + "example : FourColor.CfReducible FourColor.$configuration := FourColor.$($configuration)_reducible"

    $audit = @'
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let some (.thmInfo finalInfo) := env.find? @@FourColor.CONFIG_final |
    throwError "missing certificate final proof"
  let some (.thmInfo endpointInfo) := env.find? @@FourColor.CONFIG_reducible |
    throwError "missing reducibility proof"
  let finalReferences := finalInfo.value.getUsedConstantsAsSet
  let fullLemma := @@FourColor.Engine.checkFinal_eq_checkFinalB
  let halfEqLemma := @@FourColorInsight.checkFinal_eq_checkFinalHalfB
  let halfOfLemma := @@FourColorInsight.checkFinal_of_checkFinalHalfB
  let full := finalReferences.contains fullLemma
  let halfEq := finalReferences.contains halfEqLemma
  let halfOf := finalReferences.contains halfOfLemma
  let half := halfEq || halfOf
  let usesFinal := endpointInfo.value.getUsedConstantsAsSet.contains @@FourColor.CONFIG_final
  unless full != half && !(halfEq && halfOf) && usesFinal do
    throwError "unexpected direct reducibility proof path"
  let selectedFinalLemma := if full then fullLemma else if halfOf then halfOfLemma else halfEqLemma
  logInfo m!"CONFIG: certificate proof path full={full} half={half} uses_final={usesFinal} lemma={selectedFinalLemma.toString}"

#print axioms FourColor.CONFIG_reducible
'@
    $instrumented += [Environment]::NewLine + $audit.Replace('CONFIG', $configuration).Replace('@@', [string][char]96)

    $modulePath = Join-Path $fixtureDir "$Name.lean"
    Set-Content -LiteralPath $modulePath -Value $instrumented -Encoding utf8NoBOM
    return [pscustomobject][ordered]@{
        fixture = $Name
        configuration = $configuration
        originalSource = $path
        originalSha256 = (Get-FileHash -LiteralPath $path).Hash.ToLowerInvariant()
        measuredSource = $modulePath
        measuredSha256 = (Get-FileHash -LiteralPath $modulePath).Hash.ToLowerInvariant()
    }
}

function Measure-LeanProcess {
    param(
        [string] $Executable,
        [string[]] $CommandArguments,
        [System.Collections.IDictionary] $CommandEnvironment,
        [string] $WorkingDirectory,
        [string] $StandardOutput,
        [string] $StandardError
    )

    $info = [Diagnostics.ProcessStartInfo]::new()
    $info.FileName = $Executable
    $info.WorkingDirectory = $WorkingDirectory
    $info.UseShellExecute = $false
    $info.CreateNoWindow = $true
    $info.RedirectStandardOutput = $true
    $info.RedirectStandardError = $true
    $info.StandardOutputEncoding = [Text.UTF8Encoding]::new()
    $info.StandardErrorEncoding = [Text.UTF8Encoding]::new()
    foreach ($argument in $CommandArguments) { $info.ArgumentList.Add($argument) }
    foreach ($name in $CommandEnvironment.Keys) {
        if ($null -eq $CommandEnvironment[$name]) { $null = $info.Environment.Remove($name) }
        else { $info.Environment[$name] = $CommandEnvironment[$name] }
    }

    $process = [Diagnostics.Process]::new()
    $process.StartInfo = $info
    try {
        $started = [DateTimeOffset]::UtcNow
        $clock = [Diagnostics.Stopwatch]::StartNew()
        if (!$process.Start()) { throw "Could not launch $Executable." }
        $out = $process.StandardOutput.ReadToEndAsync()
        $err = $process.StandardError.ReadToEndAsync()
        $peak = [long]0
        $samples = 0
        $timedOut = $false
        do {
            try {
                $process.Refresh()
                $peak = [Math]::Max($peak, $process.PeakWorkingSet64)
                $samples++
            }
            catch [InvalidOperationException] {
                if (!$process.HasExited) { throw }
            }
            if ($clock.Elapsed.TotalSeconds -ge $TimeoutSeconds -and !$process.HasExited) {
                $timedOut = $true
                $process.Kill()
            }
        } until ($process.WaitForExit($MemorySampleMilliseconds))
        $clock.Stop()
        $exitCode = $process.ExitCode
        $out.GetAwaiter().GetResult() | Set-Content -LiteralPath $StandardOutput -NoNewline -Encoding utf8NoBOM
        $err.GetAwaiter().GetResult() | Set-Content -LiteralPath $StandardError -NoNewline -Encoding utf8NoBOM
        return [pscustomobject][ordered]@{
            started = $started.ToString('o')
            ended = [DateTimeOffset]::UtcNow.ToString('o')
            wallMs = [Math]::Round($clock.Elapsed.TotalMilliseconds, 3)
            peakLeanWorkingSetBytes = $peak
            peakSamples = $samples
            timedOut = $timedOut
            exitCode = $exitCode
        }
    }
    finally { $process.Dispose() }
}

function Invoke-CertificateTrial {
    param([int] $Trial, [object] $Fixture, [string] $Mode, [object] $Context)

    $directory = (New-Item -Path (Join-Path $results ("trial-{0:D2}/{1}/{2}" -f $Trial, $Fixture.fixture, $Mode)) -ItemType Directory -Force).FullName
    $modeValue = if ($Mode -ceq 'baseline') { 'false' } else { 'true' }
    $olean = Join-Path $directory "$($Fixture.fixture).olean"
    $stdout = Join-Path $directory 'stdout.log'
    $stderr = Join-Path $directory 'stderr.log'
    $arguments = @(
        "--root=$fixtureDir", '-Dengine.gen.verbose=true', "-Dengine.gen.halfCoverage=$modeValue",
        '-o', $olean, '-i', (Join-Path $directory "$($Fixture.fixture).ilean"), $Fixture.measuredSource
    )
    $run = Measure-LeanProcess $Context.executable $arguments $Context.commandEnvironment $Context.root $stdout $stderr
    $record = [ordered]@{
        trial = $Trial
        fixture = $Fixture.fixture
        mode = $Mode
        halfCoverage = ($modeValue -ceq 'true')
        sourceSha256 = $Fixture.measuredSha256
        executable = $Context.executable
        args = $arguments
        workingDirectory = $Context.root
        started = $run.started
        ended = $run.ended
        wallMs = $run.wallMs
        peakLeanWorkingSetBytes = $run.peakLeanWorkingSetBytes
        peakSamples = $run.peakSamples
        timedOut = $run.timedOut
        exitCode = $run.exitCode
        stdout = $stdout
        stderr = $stderr
        success = $false
    }
    try {
        if ($run.timedOut -or $run.exitCode -ne 0) { throw "Lean failed or timed out. See $stdout and $stderr." }
        if ($run.peakLeanWorkingSetBytes -le 0) { throw 'No peak working set observation was recorded.' }
        $file = Get-Item -LiteralPath $olean
        if ($file.Length -le 0) { throw "Lean did not produce a nonempty .olean: $olean" }
        $metadata = Read-CertificateLog -Text (Get-Content -LiteralPath $stdout -Raw -Encoding utf8) -Configuration $Fixture.configuration
        $expectedMode = if ($Mode -ceq 'baseline') { 'full' } else { 'half' }
        if ($metadata.finalCoverageMode -cne $expectedMode) {
            throw "Generator reported $($metadata.finalCoverageMode) when $expectedMode was requested."
        }
        if (!$metadata.proofPath[$expectedMode]) {
            throw "Direct final proof path does not use expected $expectedMode equality."
        }
        foreach ($property in $metadata.PSObject.Properties) { $record[$property.Name] = $property.Value }
        $record['oleanBytes'] = $file.Length
        $record['success'] = $true
        return [pscustomobject]$record
    }
    catch {
        $record['error'] = $_.Exception.Message
        throw
    }
    finally {
        [pscustomobject]$record | ConvertTo-Json -Depth 12 -Compress | Add-Content -LiteralPath $trialsLog -Encoding utf8NoBOM
    }
}

function Get-Median {
    param([double[]] $Numbers)

    $ordered = @($Numbers | Sort-Object)
    $mid = [int][Math]::Floor($ordered.Count / 2)
    if ($ordered.Count % 2 -eq 1) { return $ordered[$mid] }
    return ($ordered[$mid - 1] + $ordered[$mid]) / 2
}

$inputs = @($Fixtures | ForEach-Object { New-BenchmarkFixture $_ })
if ($inputs.Count -ne @($inputs.fixture | Sort-Object -Unique).Count -or !$inputs.Count) { throw 'Pass distinct certificate fixture names.' }

Invoke-FourColorBuildLock {
    $base = Resolve-LakeEnvironment $root
    $candidate = if ($candidateRoot -ceq $root) { $base } else { Resolve-LakeEnvironment $candidateRoot }
    if ($base.version -cne $candidate.version) { throw 'Baseline and candidate Lean toolchains differ.' }
    [ordered]@{
        baselineRoot = $base.root
        candidateRoot = $candidate.root
        explicitLeanPathPrefix = $extraLeanPaths
        baselineManifestSha256 = $base.manifestSha256
        candidateManifestSha256 = $candidate.manifestSha256
        fixtureRoot = $fixtureSources
        fixtures = $inputs
        toolchain = $base.version
        baselineLean = $base.executable
        candidateLean = $candidate.executable
        os = [Environment]::OSVersion.VersionString
        processorCount = [Environment]::ProcessorCount
        pwshVersion = $PSVersionTable.PSVersion.ToString()
        trialsPerFixtureAndMode = $Trials
        memorySampleMilliseconds = $MemorySampleMilliseconds
        memoryMetric = 'Maximum observed native Windows PeakWorkingSet64 for direct lean.exe. Includes mapped pages and excludes the Lake setup and PowerShell runner.'
        order = 'Alternating baseline/candidate order within fixtures across sequential paired trials. OS file cache is not flushed.'
    } | ConvertTo-Json -Depth 12 | Set-Content -LiteralPath (Join-Path $results 'environment.json') -Encoding utf8NoBOM

    $records = foreach ($trial in 1..$Trials) {
        $arms = if ($trial % 2) { @('baseline', 'candidate') } else { @('candidate', 'baseline') }
        foreach ($fixture in $inputs) {
            foreach ($mode in $arms) {
                $context = if ($mode -ceq 'baseline') { $base } else { $candidate }
                $row = Invoke-CertificateTrial $trial $fixture $mode $context
                Write-Host "$($row.fixture) trial $trial $mode PASS wall_ms=$($row.wallMs) peak_lean_bytes=$($row.peakLeanWorkingSetBytes) olean_bytes=$($row.oleanBytes)"
                $row
            }
        }
    }
    $columns = @('fixture', 'trial', 'mode', 'success', 'exitCode', 'ring', 'rounds', 'checkpoints', 'checkpointSteps',
        'checkpointBytes', 'oleanBytes', 'wallMs', 'nativeMs',
        @{name = 'kernelFinalMs'; expression = { $_.kernelPhaseMs['final'] }}, 'peakLeanWorkingSetBytes', 'peakSamples',
        @{name = 'finalLemma'; expression = { $_.proofPath.finalLemma }})
    $records | Select-Object -Property $columns | Export-Csv -LiteralPath (Join-Path $results 'trials.csv') -NoTypeInformation -Encoding utf8NoBOM

    $summary = foreach ($fixture in $inputs) {
        foreach ($mode in 'baseline', 'candidate') {
            $rows = @($records | Where-Object { $_.fixture -ceq $fixture.fixture -and $_.mode -ceq $mode })
            foreach ($field in 'ring', 'rounds', 'checkpointSteps', 'checkpoints', 'checkpointBytes', 'oleanBytes') {
                if (@($rows | ForEach-Object { $_.$field } | Sort-Object -Unique).Count -ne 1) {
                    throw "Deterministic $field drift for $($fixture.fixture) $mode."
                }
            }
            $finalLemmas = @($rows | ForEach-Object { $_.proofPath.finalLemma } | Sort-Object -Unique)
            if ($finalLemmas.Count -ne 1) { throw "Final proof lemma drift for $($fixture.fixture) $mode." }
            [pscustomobject][ordered]@{
                fixture = $fixture.fixture
                mode = $mode
                successfulTrials = $rows.Count
                ring = $rows[0].ring
                rounds = $rows[0].rounds
                checkpoints = $rows[0].checkpoints
                checkpointBytes = $rows[0].checkpointBytes
                oleanBytes = $rows[0].oleanBytes
                medianWallMs = Get-Median $rows.wallMs
                medianNativeMs = Get-Median $rows.nativeMs
                medianFinalKernelMs = Get-Median @($rows | ForEach-Object { $_.kernelPhaseMs['final'] })
                medianPeakLeanWorkingSetBytes = Get-Median $rows.peakLeanWorkingSetBytes
                finalLemma = $finalLemmas[0]
            }
        }
    }
    $summary | Export-Csv -LiteralPath (Join-Path $results 'summary.csv') -NoTypeInformation -Encoding utf8NoBOM
    $summary
}
