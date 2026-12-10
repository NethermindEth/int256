using System.Runtime.CompilerServices;

namespace Nethermind.Int256;

// Mirrors the production scalar Int256.RightShift; the case symbol mutates its top-limb shift.
public readonly struct Int256
{
    private readonly UInt256 _value;

    /// <summary>Executes the selected arithmetic right shift fixture.</summary>
    public static void RightShift(in Int256 x, int n, out Int256 res) => Rsh(x, n, out res);

    private static void Rsh(in Int256 x, int n, out Int256 res)
    {
        ulong x0 = x._value.u0, x1 = x._value.u1, x2 = x._value.u2, x3 = x._value.u3;
        long top = unchecked((long)x3);

        int wordShift = n >> 6;
        if ((uint)wordShift >= 4u)
        {
            if (wordShift >= 0 || (n & 63) == 0)
            {
                ulong saturated = (ulong)(top >> 63);
                SetLimbs(out res, saturated, saturated, saturated, saturated);
                return;
            }

            wordShift = 0;
        }

        int bitShift = n & 63;
        int carryShift = 63 - bitShift;
#if SAR_LOGICAL_TOP
        ulong shiftedTop = x3 >> bitShift;
#else
        ulong shiftedTop = (ulong)(top >> bitShift);
#endif
        if (wordShift == 0)
        {
            SetLimbs(out res,
                (x0 >> bitShift) | ((x1 << 1) << carryShift),
                (x1 >> bitShift) | ((x2 << 1) << carryShift),
                (x2 >> bitShift) | ((x3 << 1) << carryShift),
                shiftedTop);
        }
        else if (wordShift == 1)
        {
            SetLimbs(out res,
                (x1 >> bitShift) | ((x2 << 1) << carryShift),
                (x2 >> bitShift) | ((x3 << 1) << carryShift),
                shiftedTop,
                (ulong)(top >> 63));
        }
        else if (wordShift == 2)
        {
            ulong fill = (ulong)(top >> 63);
            SetLimbs(out res, (x2 >> bitShift) | ((x3 << 1) << carryShift), shiftedTop, fill, fill);
        }
        else
        {
            ulong fill = (ulong)(top >> 63);
            SetLimbs(out res, shiftedTop, fill, fill, fill);
        }
    }

    private static void SetLimbs(out Int256 res, ulong z0, ulong z1, ulong z2, ulong z3)
    {
        Unsafe.SkipInit(out res);
        UInt256.SetLimbs(out Unsafe.As<Int256, UInt256>(ref res), z0, z1, z2, z3);
    }
}
