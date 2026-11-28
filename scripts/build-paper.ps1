[CmdletBinding()]
param([Parameter(Mandatory)][string] $Results)
$ErrorActionPreference = 'Stop'
. (Join-Path $PSScriptRoot 'NativeLog.ps1')
$root = Split-Path -Parent $PSScriptRoot
$Results = $ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($Results)
$null = New-Item -ItemType Directory -Force -Path $Results
$build = Join-Path $Results 'tex'
if (Test-Path -LiteralPath $build) { throw "Paper build requires a new directory: $build" }
$null = New-Item -ItemType Directory -Path $build
$log = Join-Path $Results 'paper-build.log'
Push-Location -LiteralPath (Join-Path $root 'paper')
try {
    Invoke-ResearchNative latexmk @('-v') $log
    Invoke-ResearchNative latexmk @('-norc','-xelatex','-halt-on-error','-interaction=nonstopmode',
        '-file-line-error','-no-shell-escape',"-outdir=$build",'main.tex') $log
    $texLog = Join-Path $build 'main.log'
    $pdf = Join-Path $build 'main.pdf'
    if (!(Test-Path -LiteralPath $pdf -PathType Leaf) -or (Get-Item -LiteralPath $pdf).Length -eq 0) {
        throw 'Missing paper PDF.'
    }
    $issues = Select-String -LiteralPath $texLog -Pattern @(
        'undefined (citations?|references?)','Citation .* undefined','Reference .* undefined',
        'Label .* multiply defined','Missing character:','Overfull \\[hv]box','Empty bibliography'
    )
    if ($issues) { throw ($issues -join [Environment]::NewLine) }
    Copy-Item -LiteralPath $texLog -Destination (Join-Path $Results 'paper-tex.log')
    Copy-Item -LiteralPath $pdf -Destination (Join-Path $Results 'paper.pdf')
    $info = Join-Path $Results 'paper-pdfinfo.txt'
    Invoke-ResearchNative pdfinfo @($pdf) $log $info
    $pages = @(Get-Content -LiteralPath $info | Select-String '^Pages:\s+([1-9][0-9]*)$')
    if ($pages.Count -ne 1) { throw 'Cannot determine page count.' }
    $count = [int]$pages[0].Matches[0].Groups[1].Value
    Invoke-ResearchNative pdftoppm @('-r','100','-png',$pdf,(Join-Path $Results 'page')) $log
    if (@(Get-ChildItem -LiteralPath $Results -Filter 'page-*.png').Count -ne $count) {
        throw 'Incomplete PDF page render.'
    }
    Get-FileHash -LiteralPath (Join-Path $Results 'paper.pdf') -Algorithm SHA256 |
        Select-Object Algorithm,Hash | ConvertTo-Json | Set-Content -LiteralPath (Join-Path $Results 'paper-sha256.json') -Encoding utf8
}
finally { Pop-Location }

