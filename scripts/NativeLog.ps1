function Invoke-ResearchNative {
    param(
        [Parameter(Mandatory)] [string] $Executable,
        [Parameter(Mandatory)] [string[]] $Arguments,
        [Parameter(Mandatory)] [string] $Log,
        [string] $Capture
    )
    $resolved = (Get-Command -Name $Executable -CommandType Application -ErrorAction Stop | Select-Object -First 1).Source
    $ErrorActionPreference = 'Continue'
    $PSNativeCommandUseErrorActionPreference = $false
    "$(Get-Date -Format o) cwd=$((Get-Location).Path) command=$resolved $($Arguments | ConvertTo-Json -Compress)" |
        Tee-Object -FilePath $Log -Append | Out-Host
    if ($Capture) { Set-Content -LiteralPath $Capture -Value '' -NoNewline -Encoding utf8 }
    & $resolved @Arguments 2>&1 | ForEach-Object {
        $line = $_.ToString()
        if ($Capture) { Add-Content -LiteralPath $Capture -Value $line -Encoding utf8 }
        $line
    } | Tee-Object -FilePath $Log -Append | Out-Host
    $code = $LASTEXITCODE
    "$(Get-Date -Format o) exit=$code" | Tee-Object -FilePath $Log -Append | Out-Host
    if ($code -ne 0) { throw "$Executable exited with $code; see $Log" }
}
