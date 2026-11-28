// SPDX-FileCopyrightText: 2025 Demerzel Solutions Limited
// SPDX-License-Identifier: MIT

using BenchmarkDotNet.Attributes;
using BenchmarkDotNet.Jobs;
using BenchmarkDotNet.Engines;
using BenchmarkDotNet.Environments;

namespace Nethermind.Int256.Benchmark;

public class EnvJobAttribute(Job job) : JobConfigBaseAttribute(job)
{
    protected static Job CreateJob(string id, int launchCount, int warmupCount, int iterationCount, int invocationCount, RunStrategy? runStrategy, bool baseline, string? runtimeMoniker = null)
    {
        Job job = new Job(id);
        int num = 0;
        if (launchCount != -1)
        {
            job.Run.LaunchCount = launchCount;
            num++;
        }

        if (warmupCount != -1)
        {
            job.Run.WarmupCount = warmupCount;
            num++;
        }

        if (iterationCount != -1)
        {
            job.Run.IterationCount = iterationCount;
            num++;
        }

        if (invocationCount != -1)
        {
            job.Run.InvocationCount = invocationCount;
            num++;
            int num2 = job.Run.ResolveValue(RunMode.UnrollFactorCharacteristic, EnvironmentResolver.Instance);
            if (invocationCount % num2 != 0)
            {
                job.Run.UnrollFactor = 1;
                num++;
            }
        }

        if (runStrategy.HasValue)
        {
            job.Run.RunStrategy = runStrategy.Value;
            num++;
        }

        if (baseline)
        {
            job.Meta.Baseline = true;
        }

        Runtime? runtime = runtimeMoniker is null ? null : Runtime.Parse(runtimeMoniker);
        if (runtime is not null)
        {
            job.Infrastructure.Runtime = runtime;
            num++;
        }

        if (id == null && num == 1 && runtime is not null)
        {
            job = job.WithId(runtime.Name);
        }

        return job.Freeze();
    }
}
