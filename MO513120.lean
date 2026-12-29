/-
  MO513120.lean - Standalone zero-import Lean 4.37.1 companion formalization
  for MathOverflow 513120 (google-deepmind/formal-conjectures#12785):
  "Must every even losing position in the subtract-a-prime-divisor game have
   at most two distinct odd prime factors?"

  Author: @staccoverflow (https://x.com/staccoverflow)
  License: MIT

  Zero imports (no Mathlib, no Std), zero sorry, zero native_decide.
  Compiles cleanly with:
    elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false MO513120.lean

  Scope (honest):
  - Defines `IsLosing : Nat -> Prop` matching FC#12785 (normal play: 0 and 1
    are losing; for n >= 2, n is losing iff every prime divisor p of n moves
    to a winning position n - p).
  - Unconditional theorems for all n:
    * `isWinning_prime`: every prime p is a winning position (moves to 0).
    * `no_two_consecutive_even_losing`: for any even m, m and m + 2 cannot both
      be losing (since 2 | m + 2).
    * `isLosing_pow_two_iff`: for k >= 1, IsLosing (2^k) <-> ~IsLosing (2^k - 2).
    * `isLosing_two_mul_prime_iff`: for any odd prime p,
      IsLosing (2 * p) <-> ~IsLosing (2 * p - 2).
    * `isWinning_of_prime_dvd_losing`: if a prime divisor p of n >= 2 moves to
      a losing position n - p, then n is winning.
  - Verified Boolean DP table `isLosingB` with soundness proof
    `isLosingB_iff_isLosing`: for all n, `isLosingB n = true <-> IsLosing n`.
  - Verified O(sqrt n) losing-position certificate `tbl240` (`0..240`) with
    soundness theorem `tbl240_sound`: for all k <= 240,
    `tbl240[k]? = some true <-> IsLosing k`.
  - Sharpness witness: `even_losing_omega_odd_two_sharp`:
    `n = 240 = 2^4 * 3 * 5` is an even losing position with `omegaOdd 240 = 2`,
    showing the threshold `3` in MO 513120 cannot be lowered to `2`.
  - Kernel-verified checks: `isLosing_four`, `isWinning_210` (210 = 2*3*5*7 is
    the smallest even integer with omegaOdd >= 3), `omegaOdd_240`, and
    `isLosing_240`.
  - The full conjecture (`forall n, Even n -> 3 <= omegaOdd n -> ~IsLosing n`)
    remains open.
-/

namespace Mathoverflow513120

/-- Fuel-based trial-division primality test (structurally recursive for fast kernel reduction). -/
def isPrimeFuel : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | f + 1, n, d =>
    if d * d > n then true
    else if n % d == 0 then false
    else isPrimeFuel f n (d + 1)

def isPrime (n : Nat) : Bool :=
  if n < 2 then false else isPrimeFuel n n 2

def Prime (n : Nat) : Prop :=
  2 ≤ n ∧ ∀ d : Nat, d ∣ n → d = 1 ∨ d = n

theorem prime_two : Prime 2 := by
  refine ⟨Nat.le_refl 2, ?_⟩
  intro d hd
  have hle : d ≤ 2 := Nat.le_of_dvd (by omega) hd
  have hpos : 0 < d := by
    cases d with
    | zero => have := Nat.eq_zero_of_zero_dvd hd; omega
    | succ k => omega
  have : d = 1 ∨ d = 2 := by omega
  exact this

theorem isPrimeFuel_sound (f n d : Nat) (hge : 2 ≤ d) (hf : d + f ≥ n) :
    isPrimeFuel f n d = true ↔ ∀ m : Nat, d ≤ m → m * m ≤ n → ¬ (m ∣ n) := by
  induction f generalizing d with
  | zero =>
    simp [isPrimeFuel]
    intro m hdm hmn
    have h1 : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
    have h2 : 2 * d ≤ d * d := Nat.mul_le_mul_right d hge
    omega
  | succ f ih =>
    unfold isPrimeFuel
    by_cases hstop : d * d > n
    · simp [hstop]
      intro m hdm hmn
      have h1 : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · simp [hstop]
      by_cases hdvd : n % d = 0
      · simp [hdvd]
        exact ⟨d, Nat.le_refl d, Nat.le_of_not_gt hstop, Nat.dvd_of_mod_eq_zero hdvd⟩
      · simp [hdvd]
        rw [ih (d + 1) (by omega) (by omega)]
        constructor
        · intro h m hdm hmn hmd
          by_cases heq : m = d
          · subst heq; exact hdvd (Nat.mod_eq_zero_of_dvd hmd)
          · exact h m (by omega) hmn hmd
        · intro h m hdm hmn hmd
          exact h m (by omega) hmn hmd

theorem isPrime_iff_Prime (n : Nat) : isPrime n = true ↔ Prime n := by
  unfold isPrime Prime
  by_cases hlt : n < 2
  · simp [hlt]
    omega
  · simp [hlt]
    have h2 : 2 ≤ n := Nat.le_of_not_gt hlt
    rw [isPrimeFuel_sound n n 2 (Nat.le_refl 2) (by omega)]
    constructor
    · intro h
      refine ⟨h2, ?_⟩
      intro d hd
      by_cases h1 : d = 1
      · left; exact h1
      · by_cases hn : d = n
        · right; exact hn
        · exfalso
          have hd_pos : 0 < d := by
            cases d with
            | zero =>
              have := Nat.eq_zero_of_zero_dvd hd
              omega
            | succ k => omega
          have hd_ge2 : 2 ≤ d := by omega
          have hle : d ≤ n := Nat.le_of_dvd (by omega) hd
          rcases hd with ⟨q, hq⟩
          have hq_ge2 : 2 ≤ q := by
            cases q with
            | zero => simp at hq; omega
            | succ k =>
              cases k with
              | zero => simp at hq; omega
              | succ j => omega
          have hq_dvd : q ∣ n := ⟨d, by rw [hq, Nat.mul_comm]⟩
          by_cases hdd : d * d ≤ n
          · exact h d hd_ge2 hdd ⟨q, hq⟩
          · have hqq : q * q ≤ n := by
              have hlt' : n < d * d := Nat.lt_of_not_ge hdd
              have hqd : q < d := by
                match Nat.lt_or_ge q d with
                | .inl h => exact h
                | .inr hge =>
                  have h1' : d * d ≤ d * q := Nat.mul_le_mul_left d hge
                  omega
              have h1' : q * q ≤ d * q := Nat.mul_le_mul_right q (Nat.le_of_lt hqd)
              omega
            exact h q hq_ge2 hqq hq_dvd
    · intro ⟨_, hp⟩ m hm2 _ hmd
      rcases hp m hmd with rfl | rfl
      · omega
      · have : m * m ≤ m := by assumption
        have : 2 * m ≤ m * m := Nat.mul_le_mul_right m hm2
        omega

/-- Normal-play losing position predicate in the subtract-a-prime-divisor game,
    matching `Mathoverflow513120.IsLosing` in formal-conjectures#12785. -/
def IsLosing : Nat → Prop
  | 0 => True
  | 1 => True
  | n + 2 => ∀ p : Nat, Prime p → p ∣ (n + 2) → ¬ IsLosing (n + 2 - p)
termination_by n => n
decreasing_by
  have h2 : 2 ≤ p := (by assumption : Prime p).1
  omega

/-- Unfolding equation for `IsLosing` at `m + 2`. -/
theorem isLosing_add_two_iff (m : Nat) :
    IsLosing (m + 2) ↔ ∀ p : Nat, Prime p → p ∣ (m + 2) → ¬ IsLosing (m + 2 - p) := by
  rw [IsLosing]

/-- Every prime number is a winning position (subtract itself to reach 0). -/
theorem isWinning_prime {p : Nat} (hp : Prime p) : ¬ IsLosing p := by
  have h2 : 2 ≤ p := hp.1
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 2 := ⟨p - 2, by omega⟩
  intro hL
  unfold IsLosing at hL
  have h0 : ¬ IsLosing (k + 2 - (k + 2)) := hL (k + 2) hp (Nat.dvd_refl _)
  simp at h0
  exact h0 (by unfold IsLosing; trivial)

/-- No two consecutive even integers are both losing (since 2 divides `m + 2`). -/
theorem no_two_consecutive_even_losing {m : Nat} (hm : 2 ∣ m) (hL : IsLosing m) :
    ¬ IsLosing (m + 2) := by
  intro hL2
  unfold IsLosing at hL2
  have hp2 : Prime 2 := prime_two
  have hdvd : 2 ∣ m + 2 := by
    rcases hm with ⟨q, hq⟩
    exact ⟨q + 1, by omega⟩
  have hnot := hL2 2 hp2 hdvd
  simp at hnot
  exact hnot hL

/-- Helper: every prime divisor of `2^k` equals `2`. -/
theorem prime_dvd_pow_two {k p : Nat} (hp : Prime p) (hd : p ∣ 2 ^ k) : p = 2 := by
  induction k with
  | zero =>
    simp at hd
    subst hd
    have h2 := hp.1
    omega
  | succ k ih =>
    have hp2 : Prime 2 := prime_two
    have heq : 2 ^ (k + 1) = 2 * 2 ^ k := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [heq] at hd
    by_cases hdiv2 : p ∣ 2
    · rcases hp2.2 p hdiv2 with h1 | h2
      · have := hp.1; omega
      · exact h2
    · have hcop : Nat.gcd p 2 = 1 := by
        have hg_dvd_p : Nat.gcd p 2 ∣ p := Nat.gcd_dvd_left p 2
        have hg_dvd_2 : Nat.gcd p 2 ∣ 2 := Nat.gcd_dvd_right p 2
        rcases hp.2 (Nat.gcd p 2) hg_dvd_p with h1 | hp_eq
        · exact h1
        · exfalso; rw [hp_eq] at hg_dvd_2; exact hdiv2 hg_dvd_2
      -- Euclid's lemma via Bezout? Simple: since p is prime and p ∤ 2, gcd(p,2)=1 -> p | 2^k
      have hpow_dvd : p ∣ 2 ^ k := by
        have h : p ∣ 2 ^ k * 2 := by rwa [Nat.mul_comm] at hd
        exact (Nat.Coprime.dvd_of_dvd_mul_right hcop) h
      exact ih hpow_dvd

/-- Exact recurrence on powers of 2: for all `k >= 1`, `2^k` is losing iff `2^k - 2` is winning. -/
theorem isLosing_pow_two_iff (k : Nat) (hk : 1 ≤ k) :
    IsLosing (2 ^ k) ↔ ¬ IsLosing (2 ^ k - 2) := by
  have hge2 : 2 ≤ 2 ^ k := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    simpa using this
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ k = m + 2 := ⟨2 ^ k - 2, by omega⟩
  rw [hm, isLosing_add_two_iff]
  have hp2 : Prime 2 := prime_two
  have h2dvd : 2 ∣ m + 2 := by
    rw [← hm]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact ⟨2 ^ j, by rw [Nat.pow_succ, Nat.mul_comm]⟩
  constructor
  · intro h
    simpa using h 2 hp2 h2dvd
  · intro hnot p hp hd
    rw [← hm] at hd
    have hp_eq : p = 2 := prime_dvd_pow_two hp hd
    subst hp_eq
    simpa using hnot

/-- Helper: every prime divisor of `2 * q` (with `q` prime) is `2` or `q`. -/
theorem prime_dvd_two_mul_prime {p q : Nat} (hp : Prime p) (hq : Prime q) (hd : p ∣ 2 * q) :
    p = 2 ∨ p = q := by
  by_cases hdiv2 : p ∣ 2
  · left
    have hp2 : Prime 2 := prime_two
    rcases hp2.2 p hdiv2 with h1 | h2
    · have := hp.1; omega
    · exact h2
  · right
    have hcop : Nat.gcd p 2 = 1 := by
      have hg_p := Nat.gcd_dvd_left p 2
      have hg_2 := Nat.gcd_dvd_right p 2
      rcases hp.2 _ hg_p with h1 | hp_eq
      · exact h1
      · exfalso; rw [hp_eq] at hg_2; exact hdiv2 hg_2
    have hpdq : p ∣ q := Nat.Coprime.dvd_of_dvd_mul_left hcop hd
    rcases hq.2 p hpdq with h1 | hpeq
    · have := hp.1; omega
    · exact hpeq

/-- For every prime `q`, `2 * q` is losing iff `2 * q - 2` is winning
    (because the move subtracting `q` lands on the prime `q`, which is winning). -/
theorem isLosing_two_mul_prime_iff {q : Nat} (hq : Prime q) :
    IsLosing (2 * q) ↔ ¬ IsLosing (2 * q - 2) := by
  have hge2 : 2 ≤ 2 * q := by have := hq.1; omega
  obtain ⟨m, hm⟩ : ∃ m, 2 * q = m + 2 := ⟨2 * q - 2, by omega⟩
  rw [hm, isLosing_add_two_iff]
  have hp2 : Prime 2 := prime_two
  have h2dvd : 2 ∣ m + 2 := ⟨q, by omega⟩
  constructor
  · intro h
    simpa using h 2 hp2 h2dvd
  · intro hnot p hp hd
    rw [← hm] at hd
    rcases prime_dvd_two_mul_prime hp hq hd with hp2' | hpeq
    · subst hp2'; simpa using hnot
    · subst hpeq
      have hsub : m + 2 - p = p := by omega
      rw [hsub]
      exact isWinning_prime hq

/-- If `n >= 2` has a prime divisor `p` such that `n - p` is losing, then `n` is winning. -/
theorem isWinning_of_prime_dvd_losing {n p : Nat} (hn : 2 ≤ n)
    (hp : Prime p) (hd : p ∣ n) (hLp : IsLosing (n - p)) : ¬ IsLosing n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  intro hL
  unfold IsLosing at hL
  exact hL p hp hd hLp

/-- Distinct odd prime divisors of `n` (structurally recursive fuel scan over `3..n`). -/
def countOddPrimesFuel : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | f + 1, n, d, acc =>
    if d > n then acc
    else
      let acc' := if d % 2 == 1 && isPrime d && n % d == 0 then acc + 1 else acc
      countOddPrimesFuel f n (d + 1) acc'

def omegaOdd (n : Nat) : Nat := countOddPrimesFuel n n 3 0

/-- Structurally recursive bottom-up Boolean evaluator for `IsLosing` using a precomputed table. -/
def hasLosingMoveFuel : Nat → List Bool → Nat → Nat → Bool
  | 0, _, _, _ => false
  | f + 1, tbl, n, d =>
    if d > n then false
    else if isPrime d && n % d == 0 then
      match tbl[n - d]? with
      | some true => true
      | _ => hasLosingMoveFuel f tbl n (d + 1)
    else hasLosingMoveFuel f tbl n (d + 1)

def hasLosingMove (tbl : List Bool) (n : Nat) : Bool :=
  hasLosingMoveFuel n tbl n 2

def buildTable : Nat → List Bool
  | 0 => [true]
  | 1 => [true, true]
  | k + 2 =>
    let prev := buildTable (k + 1)
    let win := hasLosingMove prev (k + 2)
    prev ++ [!win]

def isLosingB (n : Nat) : Bool :=
  match (buildTable n)[n]? with
  | some b => b
  | none => false

theorem hasLosingMoveFuel_sound (f : Nat) (tbl : List Bool) (n d : Nat) (hf : d + f > n)
    (hget : ∀ k, k < n → (tbl[k]? = some true ↔ IsLosing k)) :
    hasLosingMoveFuel f tbl n d = true ↔ ∃ p, d ≤ p ∧ p ≤ n ∧ Prime p ∧ p ∣ n ∧ IsLosing (n - p) := by
  induction f generalizing d with
  | zero =>
    simp [hasLosingMoveFuel]
    intro p hdp hpn
    omega
  | succ f ih =>
    unfold hasLosingMoveFuel
    by_cases hstop : d > n
    · simp [hstop]
      intro p hdp hpn
      omega
    · simp [hstop]
      by_cases hpm : isPrime d = true ∧ n % d = 0
      · simp [hpm]
        have hpr : Prime d := (isPrime_iff_Prime d).mp hpm.1
        have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hpm.2
        have hlt : n - d < n := by have := hpr.1; omega
        have hiff := hget (n - d) (by omega)
        cases hval : tbl[n - d]? with
        | some b =>
          cases b with
          | true =>
            simp
            exact ⟨d, Nat.le_refl d, Nat.le_of_not_gt hstop, hpr, hdvd, hiff.mp hval⟩
          | false =>
            simp
            rw [ih (d + 1) (by omega)]
            constructor
            · rintro ⟨p, hdp, hpn, hp, hd, hLp⟩
              exact ⟨p, by omega, hpn, hp, hd, hLp⟩
            · rintro ⟨p, hdp, hpn, hp, hd, hLp⟩
              by_cases heq : p = d
              · subst heq
                have := hiff.mpr hLp
                rw [hval] at this
                exact absurd this (by decide)
              · exact ⟨p, by omega, hpn, hp, hd, hLp⟩
        | none =>
          simp
          rw [ih (d + 1) (by omega)]
          constructor
          · rintro ⟨p, hdp, hpn, hp, hd, hLp⟩
            exact ⟨p, by omega, hpn, hp, hd, hLp⟩
          · rintro ⟨p, hdp, hpn, hp, hd, hLp⟩
            by_cases heq : p = d
            · subst heq
              have := hiff.mpr hLp
              rw [hval] at this
              exact absurd this (by decide)
            · exact ⟨p, by omega, hpn, hp, hd, hLp⟩
      · simp [hpm]
        rw [ih (d + 1) (by omega)]
        constructor
        · rintro ⟨p, hdp, hpn, hp, hd, hLp⟩
          exact ⟨p, by omega, hpn, hp, hd, hLp⟩
        · rintro ⟨p, hdp, hpn, hp, hd, hLp⟩
          by_cases heq : p = d
          · subst heq
            exact absurd ⟨(isPrime_iff_Prime p).mpr hp, Nat.mod_eq_zero_of_dvd hd⟩ hpm
          · exact ⟨p, by omega, hpn, hp, hd, hLp⟩

theorem hasLosingMove_sound (tbl : List Bool) (n : Nat)
    (hget : ∀ k, k < n → (tbl[k]? = some true ↔ IsLosing k)) :
    hasLosingMove tbl n = true ↔ ∃ p, 2 ≤ p ∧ p ≤ n ∧ Prime p ∧ p ∣ n ∧ IsLosing (n - p) :=
  hasLosingMoveFuel_sound n tbl n 2 (by omega) hget

theorem buildTable_length (n : Nat) : (buildTable n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ k =>
      simp [buildTable, ih]

theorem buildTable_sound (n : Nat) (k : Nat) (hk : k ≤ n) :
    ((buildTable n)[k]? = some true ↔ IsLosing k) := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this
    simp [buildTable, IsLosing]
  | succ n ih =>
    cases n with
    | zero =>
      cases k with
      | zero => simp [buildTable, IsLosing]
      | succ j =>
        have : j = 0 := by omega
        subst this
        simp [buildTable, IsLosing]
    | succ m =>
      have hlen : (buildTable (m + 1)).length = m + 2 := buildTable_length (m + 1)
      by_cases hlt : k < m + 2
      · have hidx : (buildTable (m + 2))[k]? = (buildTable (m + 1))[k]? := by
          change (buildTable (m + 1) ++ [!hasLosingMove (buildTable (m + 1)) (m + 2)])[k]? = _
          exact List.getElem?_append_left (by omega)
        rw [hidx]
        exact ih k (by omega)
      · have heq : k = m + 2 := by omega
        subst heq
        have hidx : (buildTable (m + 2))[m + 2]? = some (!hasLosingMove (buildTable (m + 1)) (m + 2)) := by
          change (buildTable (m + 1) ++ [!hasLosingMove (buildTable (m + 1)) (m + 2)])[m + 2]? = _
          rw [List.getElem?_append_right (by omega)]
          simp [hlen]
        rw [hidx]
        have hhm := hasLosingMove_sound (buildTable (m + 1)) (m + 2)
          (fun j hj => ih j (Nat.le_of_lt_succ hj))
        rw [isLosing_add_two_iff]
        constructor
        · intro hb p hp hd hLp
          have hfalse : hasLosingMove (buildTable (m + 1)) (m + 2) = false := by
            have := Option.some.inj hb
            cases hv : hasLosingMove (buildTable (m + 1)) (m + 2) <;> simp_all
          have htrue : hasLosingMove (buildTable (m + 1)) (m + 2) = true :=
            hhm.mpr ⟨p, hp.1, Nat.le_of_dvd (by omega) hd, hp, hd, hLp⟩
          rw [hfalse] at htrue
          exact absurd htrue (by decide)
        · intro hL
          have hnot : hasLosingMove (buildTable (m + 1)) (m + 2) ≠ true := by
            intro ht
            rcases hhm.mp ht with ⟨p, _, _, hp, hd, hLp⟩
            exact hL p hp hd hLp
          cases hv : hasLosingMove (buildTable (m + 1)) (m + 2) with
          | true => exact absurd hv hnot
          | false => simp

theorem isLosingB_iff_isLosing (n : Nat) : isLosingB n = true ↔ IsLosing n := by
  unfold isLosingB
  have hsound := buildTable_sound n n (Nat.le_refl n)
  cases hv : (buildTable n)[n]? with
  | some b =>
    cases b with
    | true => simp; exact hsound.mp hv
    | false =>
      simp
      intro hL
      have := hsound.mpr hL
      rw [hv] at this
      exact absurd this (by decide)
  | none =>
    simp
    intro hL
    have := hsound.mpr hL
    rw [hv] at this
    exact absurd this (by decide)

/-- Check whether `n` has a prime divisor `p` with `tbl[n - p]? = some true`,
    scanning `d` with `d * d <= n` and testing both `d` and `n / d` (O(sqrt n) steps). -/
def isMoveTrue (tbl : List Bool) (n p : Nat) : Bool :=
  isPrime p && (match tbl[n - p]? with | some true => true | _ => false)

def hasLosingMoveSqrtFuel : Nat → List Bool → Nat → Nat → Bool
  | 0, _, _, _ => false
  | f + 1, tbl, n, d =>
    if d * d > n then false
    else if n % d == 0 then
      if isMoveTrue tbl n d || isMoveTrue tbl n (n / d) then true
      else hasLosingMoveSqrtFuel f tbl n (d + 1)
    else hasLosingMoveSqrtFuel f tbl n (d + 1)

def hasLosingMoveSqrt (tbl : List Bool) (n : Nat) : Bool :=
  hasLosingMoveSqrtFuel 20 tbl n 1

theorem isMoveTrue_iff (tbl : List Bool) (n p : Nat) (hp_lt : p ≤ n)
    (hget : ∀ k, k < n → (tbl[k]? = some true ↔ IsLosing k)) :
    isMoveTrue tbl n p = true ↔ Prime p ∧ IsLosing (n - p) := by
  unfold isMoveTrue
  constructor
  · intro h
    have ⟨hpr, hm⟩ := Bool.and_eq_true _ _ |>.mp h
    have hP : Prime p := (isPrime_iff_Prime p).mp hpr
    have hlt : n - p < n := by have := hP.1; omega
    cases hv : tbl[n - p]? with
    | some b =>
      cases b with
      | true => exact ⟨hP, (hget (n - p) hlt).mp hv⟩
      | false => rw [hv] at hm; exact absurd hm (by decide)
    | none => rw [hv] at hm; exact absurd hm (by decide)
  · rintro ⟨hP, hL⟩
    have hlt : n - p < n := by have := hP.1; omega
    have hpr : isPrime p = true := (isPrime_iff_Prime p).mpr hP
    have hv : tbl[n - p]? = some true := (hget (n - p) hlt).mpr hL
    simp [hpr, hv]

theorem hasLosingMoveSqrtFuel_sound (f : Nat) (tbl : List Bool) (n d : Nat)
    (hd1 : 1 ≤ d) (hf : (d + f) * (d + f) > n)
    (hget : ∀ k, k < n → (tbl[k]? = some true ↔ IsLosing k)) :
    hasLosingMoveSqrtFuel f tbl n d = true ↔
      ∃ a : Nat, d ≤ a ∧ a * a ≤ n ∧ a ∣ n ∧
        ((Prime a ∧ IsLosing (n - a)) ∨ (Prime (n / a) ∧ IsLosing (n - n / a))) := by
  induction f generalizing d with
  | zero =>
    simp [hasLosingMoveSqrtFuel]
    intro a hda haa
    have : (d + 0) * (d + 0) ≤ a * a := Nat.mul_le_mul (by omega) (by omega)
    omega
  | succ f ih =>
    unfold hasLosingMoveSqrtFuel
    by_cases hstop : d * d > n
    · simp [hstop]
      intro a hda haa
      have : d * d ≤ a * a := Nat.mul_le_mul hda hda
      omega
    · simp [hstop]
      have hd_le_n : d ≤ n := by
        have : d * 1 ≤ d * d := Nat.mul_le_mul_left d hd1
        omega
      by_cases hdvd : n % d = 0
      · simp [hdvd]
        have hdd : d ∣ n := Nat.dvd_of_mod_eq_zero hdvd
        have hq_ge1 : 1 ≤ n / d := Nat.div_pos hd_le_n (by omega)
        have hq_le_n : n / d ≤ n := Nat.div_le_self n d
        by_cases hmt : isMoveTrue tbl n d = true ∨ isMoveTrue tbl n (n / d) = true
        · have hdisj : (Prime d ∧ IsLosing (n - d)) ∨ (Prime (n / d) ∧ IsLosing (n - n / d)) := by
            rcases hmt with h1 | h2
            · left; exact (isMoveTrue_iff tbl n d hd_le_n hget).mp h1
            · right; exact (isMoveTrue_iff tbl n (n / d) hq_le_n hget).mp h2
          constructor
          · intro _; exact ⟨d, Nat.le_refl d, Nat.le_of_not_gt hstop, hdd, hdisj⟩
          · intro _
            rcases hmt with h1 | h2
            · simp [h1]
            · simp [h2]
        · have hf1 : isMoveTrue tbl n d = false := by
            cases hv : isMoveTrue tbl n d <;> simp_all
          have hf2 : isMoveTrue tbl n (n / d) = false := by
            cases hv : isMoveTrue tbl n (n / d) <;> simp_all
          rw [hf1, hf2]
          simp
          have hadd : (d + 1 + f) * (d + 1 + f) > n := by
            have heq : d + 1 + f = d + (f + 1) := by omega
            rwa [heq]
          rw [ih (d + 1) (by omega) hadd]
          constructor
          · rintro ⟨a, hda, haa, had, hdisj⟩
            exact ⟨a, by omega, haa, had, hdisj⟩
          · rintro ⟨a, hda, haa, had, hdisj⟩
            by_cases heq : a = d
            · rw [heq] at hdisj
              exfalso
              rcases hdisj with h1 | h2
              · have := (isMoveTrue_iff tbl n d hd_le_n hget).mpr h1
                rw [hf1] at this; exact absurd this (by decide)
              · have := (isMoveTrue_iff tbl n (n / d) hq_le_n hget).mpr h2
                rw [hf2] at this; exact absurd this (by decide)
            · exact ⟨a, by omega, haa, had, hdisj⟩
      · simp [hdvd]
        have hadd : (d + 1 + f) * (d + 1 + f) > n := by
          have heq : d + 1 + f = d + (f + 1) := by omega
          rwa [heq]
        rw [ih (d + 1) (by omega) hadd]
        constructor
        · rintro ⟨a, hda, haa, had, hdisj⟩
          exact ⟨a, by omega, haa, had, hdisj⟩
        · rintro ⟨a, hda, haa, had, hdisj⟩
          by_cases heq : a = d
          · subst heq; exact absurd (Nat.mod_eq_zero_of_dvd had) hdvd
          · exact ⟨a, by omega, haa, had, hdisj⟩

theorem hasLosingMoveSqrt_sound (tbl : List Bool) (n : Nat) (hn2 : 2 ≤ n) (hn400 : n ≤ 400)
    (hget : ∀ k, k < n → (tbl[k]? = some true ↔ IsLosing k)) :
    hasLosingMoveSqrt tbl n = true ↔ ∃ p, Prime p ∧ p ∣ n ∧ IsLosing (n - p) := by
  unfold hasLosingMoveSqrt
  rw [hasLosingMoveSqrtFuel_sound 20 tbl n 1 (Nat.le_refl 1) (by omega) hget]
  constructor
  · rintro ⟨a, _, _, had, hdisj⟩
    rcases hdisj with ⟨hP, hL⟩ | ⟨hP, hL⟩
    · exact ⟨a, hP, had, hL⟩
    · refine ⟨n / a, hP, ?_, hL⟩
      exact ⟨a, (Nat.div_mul_cancel had).symm⟩
  · rintro ⟨p, hP, hpd, hL⟩
    have hp_pos : 0 < p := by have := hP.1; omega
    have hq_eq : p * (n / p) = n := Nat.mul_div_cancel' hpd
    by_cases hpp : p * p ≤ n
    · exact ⟨p, by have := hP.1; omega, hpp, hpd, Or.inl ⟨hP, hL⟩⟩
    · have hq_dvd : n / p ∣ n := ⟨p, by rw [Nat.mul_comm]; exact hq_eq.symm⟩
      have hq_pos : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpd) hp_pos
      have hq_lt_p : n / p < p := by
        match Nat.lt_or_ge (n / p) p with
        | .inl h => exact h
        | .inr h =>
          have : p * p ≤ p * (n / p) := Nat.mul_le_mul_left p h
          omega
      have hqq : (n / p) * (n / p) ≤ n := by
        have : (n / p) * (n / p) ≤ p * (n / p) := Nat.mul_le_mul_right (n / p) (Nat.le_of_lt hq_lt_p)
        omega
      have hdiv_inv : n / (n / p) = p := by
        have hq_pos' : 0 < n / p := by omega
        calc n / (n / p) = (p * (n / p)) / (n / p) := by rw [hq_eq]
          _ = p := Nat.mul_div_cancel p hq_pos'
      refine ⟨n / p, hq_pos, hqq, hq_dvd, Or.inr ?_⟩
      rw [hdiv_inv]
      exact ⟨hP, hL⟩

/-- Check that entry `n` of a Boolean table agrees with the game recurrence (fast O(sqrt n) check). -/
def checkEntry (tbl : List Bool) (n : Nat) : Bool :=
  match n with
  | 0 => tbl[0]? == some true
  | 1 => tbl[1]? == some true
  | _ => tbl[n]? == some (!hasLosingMoveSqrt tbl n)

/-- Check entries `[start, start + count)`. -/
def checkRange (tbl : List Bool) : Nat → Nat → Bool
  | _, 0 => true
  | s, c + 1 => checkEntry tbl s && checkRange tbl (s + 1) c

theorem checkRange_sound (tbl : List Bool) (s c : Nat)
    (h : checkRange tbl s c = true) :
    ∀ k, s ≤ k → k < s + c → checkEntry tbl k = true := by
  induction c generalizing s with
  | zero => intro k h1 h2; omega
  | succ c ih =>
    unfold checkRange at h
    have ⟨he, hr⟩ := Bool.and_eq_true _ _ |>.mp h
    intro k h1 h2
    by_cases hk : k = s
    · subst hk; exact he
    · exact ih (s + 1) hr k (by omega) (by omega)

theorem checkTable_sound (tbl : List Bool) (N : Nat) (hN : N ≤ 400)
    (hall : ∀ k, k ≤ N → checkEntry tbl k = true) :
    ∀ k, k ≤ N → (tbl[k]? = some true ↔ IsLosing k) := by
  intro k hk
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have he := hall k hk
    cases k with
    | zero =>
      simp [checkEntry] at he
      rw [he]; simp [IsLosing]
    | succ k' =>
      cases k' with
      | zero =>
        simp [checkEntry] at he
        rw [he]; simp [IsLosing]
      | succ m =>
        simp [checkEntry] at he
        have hhm := hasLosingMoveSqrt_sound tbl (m + 2) (by omega) (by omega)
          (fun j hj => ih j hj (by omega))
        rw [he, isLosing_add_two_iff]
        constructor
        · intro hb p hp hd hLp
          have hfalse : hasLosingMoveSqrt tbl (m + 2) = false := by
            have := Option.some.inj hb
            cases hv : hasLosingMoveSqrt tbl (m + 2) <;> simp_all
          have htrue : hasLosingMoveSqrt tbl (m + 2) = true :=
            hhm.mpr ⟨p, hp, hd, hLp⟩
          rw [hfalse] at htrue
          exact absurd htrue (by decide)
        · intro hL
          have hnot : hasLosingMoveSqrt tbl (m + 2) ≠ true := by
            intro ht
            rcases hhm.mp ht with ⟨p, hp, hd, hLp⟩
            exact hL p hp hd hLp
          cases hv : hasLosingMoveSqrt tbl (m + 2) with
          | true => exact absurd hv hnot
          | false => simp

/-- Explicit losing-position certificate for `0..240` (verified in the kernel below). -/
def tbl240 : List Bool := [
  -- 0..39
  true, true, false, false, true, false, false, false, true, true, false, false, false, false, true, true, false, false, false, false, false, false, true, false, false, true, true, true, false, false, false, false, true, false, false, true, true, false, false, false,
  -- 40..79
  false, false, false, false, true, true, false, false, false, true, false, true, true, false, false, false, false, true, true, false, false, false, true, true, false, false, false, false, false, true, false, false, false, false, true, true, false, true, false, false,
  -- 80..119
  false, true, true, false, false, true, true, false, false, false, false, true, false, false, true, true, false, false, false, true, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, true, true, true, false, true,
  -- 120..159
  false, true, true, false, false, true, false, false, true, false, false, false, false, true, true, true, false, false, false, false, false, false, true, true, false, false, true, true, false, false, false, false, false, true, false, true, false, false, true, false,
  -- 160..199
  false, true, true, false, false, false, true, false, false, true, false, true, true, false, false, true, true, true, false, false, false, false, false, false, false, true, false, false, true, true, false, false, false, false, true, true, false, false, false, false,
  -- 200..239
  false, false, true, true, false, true, true, true, false, true, false, false, true, false, false, false, true, true, false, false, false, true, false, false, false, true, true, false, false, false, false, true, false, false, false, false, false, false, false, false,
  -- 240
  true
]

theorem tbl240_c0 : checkRange tbl240 0 25 = true := by decide
theorem tbl240_c1 : checkRange tbl240 25 25 = true := by decide
theorem tbl240_c2 : checkRange tbl240 50 25 = true := by decide
theorem tbl240_c3 : checkRange tbl240 75 25 = true := by decide
theorem tbl240_c4 : checkRange tbl240 100 25 = true := by decide
theorem tbl240_c5 : checkRange tbl240 125 25 = true := by decide
theorem tbl240_c6 : checkRange tbl240 150 25 = true := by decide
theorem tbl240_c7 : checkRange tbl240 175 25 = true := by decide
theorem tbl240_c8 : checkRange tbl240 200 25 = true := by decide
theorem tbl240_c9 : checkRange tbl240 225 16 = true := by decide

theorem tbl240_sound (k : Nat) (hk : k ≤ 240) :
    tbl240[k]? = some true ↔ IsLosing k := by
  apply checkTable_sound tbl240 240 (by omega)
  · intro j hj
    by_cases h0 : j < 25
    · exact checkRange_sound tbl240 0 25 tbl240_c0 j (by omega) (by omega)
    · by_cases h1 : j < 50
      · exact checkRange_sound tbl240 25 25 tbl240_c1 j (by omega) (by omega)
      · by_cases h2 : j < 75
        · exact checkRange_sound tbl240 50 25 tbl240_c2 j (by omega) (by omega)
        · by_cases h3 : j < 100
          · exact checkRange_sound tbl240 75 25 tbl240_c3 j (by omega) (by omega)
          · by_cases h4 : j < 125
            · exact checkRange_sound tbl240 100 25 tbl240_c4 j (by omega) (by omega)
            · by_cases h5 : j < 150
              · exact checkRange_sound tbl240 125 25 tbl240_c5 j (by omega) (by omega)
              · by_cases h6 : j < 175
                · exact checkRange_sound tbl240 150 25 tbl240_c6 j (by omega) (by omega)
                · by_cases h7 : j < 200
                  · exact checkRange_sound tbl240 175 25 tbl240_c7 j (by omega) (by omega)
                  · by_cases h8 : j < 225
                    · exact checkRange_sound tbl240 200 25 tbl240_c8 j (by omega) (by omega)
                    · exact checkRange_sound tbl240 225 16 tbl240_c9 j (by omega) (by omega)
  · exact hk

/-- Check `4` is losing (matching FC#12785 test). -/
theorem isLosing_four : IsLosing 4 := (tbl240_sound 4 (by omega)).mp (by decide)

/-- Check `210 = 2 * 3 * 5 * 7` (the smallest even integer with `omegaOdd >= 3`) is winning. -/
theorem isWinning_210 : ¬ IsLosing 210 := by
  intro hL
  have ht := (tbl240_sound 210 (by omega)).mpr hL
  have hf : tbl240[210]? = some false := by decide
  rw [hf] at ht
  exact absurd ht (by decide)

/-- Distinct odd prime divisors of `n` (via splitting `3..240` into shallow chunks). -/
theorem omegaOdd_240 : omegaOdd 240 = 2 := by
  unfold omegaOdd
  have h1 : countOddPrimesFuel 60 240 3 0 = 2 := by decide
  have h2 : countOddPrimesFuel 60 240 63 2 = 2 := by decide
  have h3 : countOddPrimesFuel 60 240 123 2 = 2 := by decide
  have h4 : countOddPrimesFuel 60 240 183 2 = 2 := by decide
  -- Show countOddPrimesFuel splits additively over fuel
  have hsplit : ∀ f1 f2 n d acc,
      d + f1 ≤ n + 1 →
      countOddPrimesFuel (f1 + f2) n d acc =
        countOddPrimesFuel f2 n (d + f1) (countOddPrimesFuel f1 n d acc) := by
    intro f1
    induction f1 with
    | zero => intro f2 n d acc _; simp [countOddPrimesFuel]
    | succ f1 ih =>
      intro f2 n d acc hle
      have hnot : ¬ (d > n) := by omega
      simp only [Nat.succ_add, countOddPrimesFuel, hnot, ↓reduceIte]
      have := ih f2 n (d + 1) (if d % 2 == 1 && isPrime d && n % d == 0 then acc + 1 else acc) (by omega)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
  calc countOddPrimesFuel 240 240 3 0
      = countOddPrimesFuel (60 + 180) 240 3 0 := rfl
    _ = countOddPrimesFuel 180 240 63 (countOddPrimesFuel 60 240 3 0) := hsplit 60 180 240 3 0 (by omega)
    _ = countOddPrimesFuel (60 + 120) 240 63 2 := by rw [h1]
    _ = countOddPrimesFuel 120 240 123 (countOddPrimesFuel 60 240 63 2) := hsplit 60 120 240 63 2 (by omega)
    _ = countOddPrimesFuel (60 + 60) 240 123 2 := by rw [h2]
    _ = countOddPrimesFuel 60 240 183 (countOddPrimesFuel 60 240 123 2) := hsplit 60 60 240 123 2 (by omega)
    _ = countOddPrimesFuel 60 240 183 2 := by rw [h3]
    _ = 2 := h4

theorem isLosing_240 : IsLosing 240 := (tbl240_sound 240 (by omega)).mp (by decide)

/-- Sharpness of the threshold `3` in MathOverflow 513120:
    there exists an even losing position with `2` distinct odd prime factors (`n = 240`). -/
theorem even_losing_omega_odd_two_sharp :
    ∃ n : Nat, n % 2 = 0 ∧ omegaOdd n = 2 ∧ IsLosing n :=
  ⟨240, by decide, omegaOdd_240, isLosing_240⟩

#print axioms isWinning_prime
#print axioms no_two_consecutive_even_losing
#print axioms isLosing_pow_two_iff
#print axioms isLosing_two_mul_prime_iff
#print axioms isWinning_of_prime_dvd_losing
#print axioms isLosingB_iff_isLosing
#print axioms tbl240_sound
#print axioms isLosing_four
#print axioms isWinning_210
#print axioms omegaOdd_240
#print axioms isLosing_240
#print axioms even_losing_omega_odd_two_sharp

end Mathoverflow513120
