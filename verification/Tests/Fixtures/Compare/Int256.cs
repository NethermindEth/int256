namespace Nethermind.Int256;

// Mirrors the production Int256 ordering; the case symbol mutates its top-limb compare.
public readonly struct Int256
{
    private readonly UInt256 _value;

    public static bool operator <(in Int256 z, in Int256 x)
    {
#if INT256_UNSIGNED_TOP
        ulong top = z._value.u3;
        ulong xTop = x._value.u3;
#else
        long top = unchecked((long)z._value.u3);
        long xTop = unchecked((long)x._value.u3);
#endif
        if (top != xTop) return top < xTop;
        if (z._value.u2 != x._value.u2) return z._value.u2 < x._value.u2;
        if (z._value.u1 != x._value.u1) return z._value.u1 < x._value.u1;
        return z._value.u0 < x._value.u0;
    }

    public static bool operator >(in Int256 z, in Int256 x) => x < z;
}
