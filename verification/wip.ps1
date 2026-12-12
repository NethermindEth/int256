#!/usr/bin/env pwsh
# SPDX-FileCopyrightText: 2026 Demerzel Solutions Limited
# SPDX-License-Identifier: MIT

# Compiles each work-in-progress proof in manifests/wip.json against its own extraction, before it has a gate.
# A proof that leaves goals open passes with their goals printed; a Lean error or a failed extraction fails.
# Run after prepare.ps1. -Only selects entries by name.
param([string[]]$Only = @())
$ErrorActionPreference = 'Stop'
Push-Location $PSScriptRoot
try {
    $tool = '.lake/packages/leancil/Extractor/bin/Nethermind.LeanCIL.dll'
    $manifest = Get-Content -Raw manifests/wip.json | ConvertFrom-Json
    $entries = @($manifest.entries | Where-Object { $Only.Count -eq 0 -or $Only -contains $_.name })
    if ($Only.Count -gt 0 -and $entries.Count -ne $Only.Count) { throw "Unknown WIP entry in: $($Only -join ', ')" }
    $failed = @()
    foreach ($entry in $entries) {
        $output = "artifacts/wip/$($entry.name)"
        $profile = if ($entry.profile) { $entry.profile } else { 'scalar' }
        $types = if ($null -ne $entry.initializedTypes) { @($entry.initializedTypes) } else { @('Nethermind.Int256.UInt256') }
        $assume = @($types | ForEach-Object { '--assume-initialized'; $_ })
        "::group::$($entry.name)"
        & dotnet $tool extract $manifest.assembly $entry.method $output $profile @assume
        if ($LASTEXITCODE -ne 0) { $failed += "$($entry.name): extraction"; '::endgroup::'; continue }
        & dotnet $tool verify $output --proof $entry.proof --theorem $entry.theorem --proof-root . --goals
        $code = $LASTEXITCODE
        '::endgroup::'
        if ($code -eq 0) { "$($entry.name): proved"; continue }
        $messages = "$output/proof-messages.txt"
        if (Test-Path $messages) { "::group::$($entry.name) Lean messages"; Get-Content $messages | Select-Object -First 4000; '::endgroup::' }
        $report = "$output/failed.json"
        $kind = if (Test-Path $report) { (Get-Content -Raw $report | ConvertFrom-Json).kind } else { 'unknown' }
        if ($kind -eq 'unsolved-goal') { "::warning::$($entry.name): goals remain open" }
        else { $failed += "$($entry.name): $kind" }
    }
    if ($failed) { throw "WIP proofs failed: $($failed -join '; ')" }
}
finally { Pop-Location }
