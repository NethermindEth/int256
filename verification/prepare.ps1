#!/usr/bin/env pwsh
# SPDX-FileCopyrightText: 2026 Demerzel Solutions Limited
# SPDX-License-Identifier: MIT

# Resolves the LeanCIL pin, builds its tool and the Release production assembly the gates extract from, then
# writes the catalogued binding sources that proofs import. -Check compares instead of writing.
param([switch]$Check)
$ErrorActionPreference = 'Stop'
# Commands pass as one array: PowerShell would bind `--name` and `-name:value` arguments of a function itself.
function Invoke([string]$failure, [string[]]$command) {
    & $command[0] $command[1..($command.Count - 1)]
    if ($LASTEXITCODE -ne 0) { throw $failure }
}
Push-Location $PSScriptRoot
try {
    Invoke 'Dependency resolution failed' @('lake', 'update')
    Invoke 'LeanCIL build failed' @('dotnet', 'build', '.lake/packages/leancil/Extractor', '-c', 'Release')
    Invoke 'Production build failed' @('dotnet', 'build', '../src/Nethermind.Int256/Nethermind.Int256.csproj',
        '-c', 'Release', '-p:GenerateDocumentationFile=true', '-p:WarningsNotAsErrors=CS1591', '-nowarn:CS1591')
    $tool = '.lake/packages/leancil/Extractor/bin/Nethermind.LeanCIL.dll'
    $mode = if ($Check) { @('--check') } else { @() }
    Invoke 'Binding sources failed' (@('dotnet', $tool, 'bindings', 'bindings.json') + $mode)
}
finally { Pop-Location }
