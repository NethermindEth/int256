#!/usr/bin/env pwsh
# SPDX-FileCopyrightText: 2026 Demerzel Solutions Limited
# SPDX-License-Identifier: MIT

# Certifies the scalar row of every exported gate, then publishes their contracts with LeanCIL
# export-contracts. Run prepare.ps1 first. Writes artifacts/Nethermind.Int256.leancil.contracts.
param([string]$Output = 'artifacts/Nethermind.Int256.leancil.contracts')
$ErrorActionPreference = 'Stop'
Push-Location $PSScriptRoot
try {
    $tool = '.lake/packages/leancil/Extractor/bin/Nethermind.LeanCIL.dll'
    $exports = (Get-Content manifests/exports.json -Raw | ConvertFrom-Json).exports
    $selection = @($exports | ForEach-Object { '--only'; "$($_.gate)/scalar/production" })
    & dotnet $tool gates gates.json @selection
    if ($LASTEXITCODE -ne 0) { throw 'Exported gates failed' }
    $entries = foreach ($export in $exports) {
        # The scalar production row this run certified; older extractions may remain beside it.
        $artifact = @(Get-ChildItem "artifacts/gates/$($export.gate)/*/production" -Directory | Where-Object {
            (Get-Content (Join-Path $_.FullName 'identity.json') -Raw | ConvertFrom-Json).profile.Name -ceq 'scalar'
        } | Sort-Object LastWriteTimeUtc -Descending)
        if ($artifact.Count -eq 0) { throw "No scalar artifact for $($export.gate)" }
        [ordered]@{ method = $export.method; artifact = $artifact[0].FullName; contract = $export.contract; theorem = $export.theorem }
    }
    $manifest = [ordered]@{
        schema = 1
        assembly = (Resolve-Path '../src/artifacts/bin/Nethermind.Int256/release/Nethermind.Int256.dll').Path
        proofRoot = (Get-Location).Path
        interface = @([ordered]@{ module = 'Nethermind.Int256.Contracts'; source = (Resolve-Path 'Nethermind/Int256/Contracts.lean').Path })
        exports = @($entries)
    }
    New-Item -ItemType Directory -Force artifacts | Out-Null
    $manifest | ConvertTo-Json -Depth 5 | Set-Content artifacts/exports.json
    & dotnet $tool export-contracts artifacts/exports.json --output $Output
    if ($LASTEXITCODE -ne 0) { throw 'Contract export failed' }
}
finally { Pop-Location }
