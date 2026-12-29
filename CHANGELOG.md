# Changelog

## 2026-12-29

- Initial public release of `MO513120.lean` (standalone zero-import Lean `4.37.1` companion formalization for MathOverflow 513120 / `google-deepmind/formal-conjectures#12785`).
- Verified 12 headline theorems strictly under `[propext, Classical.choice, Quot.sound]`, including all-`n` structural theorems, `isLosingB_iff_isLosing`, `tbl240_sound`, `isWinning_210`, and sharpness witness `even_losing_omega_odd_two_sharp` (`240 = 2^4 * 3 * 5`).
- Added MIT `LICENSE`, `.github/FUNDING.yml`, `README.md`, and `SHA256SUMS.txt`.
