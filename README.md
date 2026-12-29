> Support independent formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# mo-513120-lean

Standalone zero-import Lean `4.37.1` companion formalization for MathOverflow 513120 (`google-deepmind/formal-conjectures#12785`: must every even losing position in the subtract-a-prime-divisor game have at most two distinct odd prime factors?).

Author: `@staccoverflow` (https://x.com/staccoverflow)

## Verified Theorems (`namespace Mathoverflow513120`)

All 12 headline theorems depend strictly on `[propext, Classical.choice, Quot.sound]` (zero imports, zero `sorry`, zero `native_decide`, zero `set_option`):

- All-`n` structural theorems:
  - `isWinning_prime`: every prime `p` is a winning position (moves to `0`).
  - `no_two_consecutive_even_losing`: for any even `m`, `m` and `m + 2` cannot both be losing (since `2 | m + 2`).
  - `isLosing_pow_two_iff`: for all `k >= 1`, `IsLosing (2^k) <-> ~IsLosing (2^k - 2)`.
  - `isLosing_two_mul_prime_iff`: for every prime `q`, `IsLosing (2 * q) <-> ~IsLosing (2 * q - 2)`.
  - `isWinning_of_prime_dvd_losing`: if `n >= 2` has a prime divisor `p` such that `n - p` is losing, then `n` is winning.
- Verified decision procedures & certificates:
  - `isLosingB_iff_isLosing`: bottom-up Boolean DP evaluator proved equivalent to `IsLosing` for all `n`.
  - `tbl240_sound`: verified `O(sqrt n)` losing-position certificate over `0..240` (`tbl240[k]? = some true <-> IsLosing k`).
- Sharpness witness & checks:
  - `isLosing_four`: `IsLosing 4` (matching the FC#12785 test case).
  - `isWinning_210`: `210 = 2 * 3 * 5 * 7` (the smallest even integer with `omegaOdd >= 3`) is winning.
  - `omegaOdd_240` & `isLosing_240`: `240 = 2^4 * 3 * 5` has `omegaOdd 240 = 2` and is losing.
  - `even_losing_omega_odd_two_sharp`: `exists n, n % 2 = 0 /\ omegaOdd n = 2 /\ IsLosing n`, proving the threshold `3` in MathOverflow 513120 cannot be lowered to `2`.

Note: `MO513120.lean` includes `#print axioms` statements at lines 797-808 so running `lean` prints axiom usage directly.

## Contents

- `MO513120.lean` (`810` lines, `33,664` bytes, SHA256 `20937034d583105c38ff522d36d58f4569e7619dce343dcc1e0094aa2845d639`)
- `LICENSE` (MIT)
- `CHANGELOG.md`
- `.github/FUNDING.yml`
- `SHA256SUMS.txt`

## Verification

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false MO513120.lean
shasum -a 256 -c SHA256SUMS.txt
```

The full conjecture (`forall n, Even n -> 3 <= omegaOdd n -> ~IsLosing n`) remains open.
