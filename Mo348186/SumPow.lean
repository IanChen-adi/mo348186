import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Sums of `m`-th powers of `u ≥ 2` consecutive positive integers are never powers of two

Main theorem: `sum_consecutive_pow_ne_two_pow`.

Notation in comments: `S = ∑_{i=1}^{u} (n+i)^m`.
-/

open Finset

namespace Mo348186

/-! ## Basic helpers -/

/-- Rewrite the `Icc 1 u` sum as a `range u` sum. -/
theorem sum_Icc_eq_sum_range (n u m : ℕ) :
    ∑ i ∈ Icc 1 u, (n + i) ^ m = ∑ i ∈ range u, (n + 1 + i) ^ m := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]
    congr 1; ring_nf

/-- For `u ≥ 2`, `m ≥ 1`, the sum is strictly larger than `u`. -/
theorem lt_sum (n u m : ℕ) (hu : 2 ≤ u) (hm : 1 ≤ m) :
    u < ∑ i ∈ Icc 1 u, (n + i) ^ m := by
  rw [sum_Icc_eq_sum_range]
  have h1 : ∑ i ∈ range u, (i + 1) ≤ ∑ i ∈ range u, (n + 1 + i) ^ m := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    calc i + 1 ≤ n + 1 + i := by omega
      _ ≤ (n + 1 + i) ^ m := Nat.le_self_pow (by omega) _
  have h2 : ∀ u, 2 ≤ u → u < ∑ i ∈ range u, (i + 1) := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base => simp [Finset.sum_range_succ]
    | succ u hu ih => rw [Finset.sum_range_succ]; omega
  exact lt_of_lt_of_le (h2 u hu) h1

/-- An odd divisor of a power of two is `1`. -/
theorem eq_one_of_odd_dvd_two_pow {q s : ℕ} (hq : Odd q) (h : q ∣ 2 ^ s) : q = 1 := by
  obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h
  rcases i with _ | i
  · rfl
  · exfalso
    rw [pow_succ] at hq
    exact (Nat.not_odd_iff_even.2 (even_two.mul_left _)) hq

/-- If `2 ^ k ≤ 2 ^ t` then `2 ^ k ∣ 2 ^ t`. -/
theorem two_pow_dvd_of_le {k t : ℕ} (h : 2 ^ k ≤ 2 ^ t) : 2 ^ k ∣ 2 ^ t :=
  pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by norm_num)).1 h)

/-! ## Fact A -/

theorem sum_range_shift_pow_zmod (a b m : ℕ) :
    ∑ i ∈ range b, (((a + i : ℕ) : ZMod b) ^ m) = ∑ i ∈ range b, ((i : ℕ) : ZMod b) ^ m := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [← ih]
    have h1 := Finset.sum_range_succ' (fun i => (((a + i : ℕ) : ZMod b) ^ m)) b
    have h2 := Finset.sum_range_succ (fun i => (((a + i : ℕ) : ZMod b) ^ m)) b
    have hb : (((a + b : ℕ) : ZMod b)) = ((a + 0 : ℕ) : ZMod b) := by
      simp
    beta_reduce at h1 h2
    rw [hb] at h2
    have : ∑ i ∈ range b, (((a + (i + 1) : ℕ) : ZMod b) ^ m)
        = ∑ i ∈ range b, (((a + 1 + i : ℕ) : ZMod b) ^ m) := by
      refine Finset.sum_congr rfl (fun i _ => ?_); ring_nf
    rw [← this]
    exact add_right_cancel (h1.symm.trans h2)

/-- **Fact A** (block form): a sum over `b * d` consecutive integers `a, a+1, …`
is congruent mod `b` to `d` times `∑_{r<b} r^m`. (`d = 1` is the plain Fact A.) -/
theorem sum_consec_pow_modEq (a b d m : ℕ) :
    ∑ i ∈ range (b * d), (a + i) ^ m ≡ d * ∑ r ∈ range b, r ^ m [MOD b] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    have := sum_range_shift_pow_zmod (a + b * d) b m
    have e : ∑ x ∈ range b, ((a : ZMod b) + ((b * d + x : ℕ) : ZMod b)) ^ m
        = ∑ x ∈ range b, (((a + b * d + x : ℕ)) : ZMod b) ^ m := by
      refine Finset.sum_congr rfl (fun x _ => ?_); push_cast; ring
    rw [e, this]; push_cast; ring

/-! ## Lemma T -/

/-- **Lemma T**: for even `m ≥ 1` and `k ≥ 1`, `∑_{r<2^k} r^m ≡ 2^(k-1) (mod 2^k)`.
(`m ≥ 1` is needed: for `m = 0` the sum is `2^k`.) -/
theorem sum_range_pow_two_pow (m k : ℕ) (hm : Even m) (hm1 : 1 ≤ m) (hk : 1 ≤ k) :
    ∑ r ∈ range (2 ^ k), r ^ m ≡ 2 ^ (k - 1) [MOD 2 ^ k] := by
  obtain ⟨j, rfl⟩ := hm
  induction k, hk using Nat.le_induction with
  | base =>
    rw [show (2:ℕ) ^ 1 = 2 by norm_num, Finset.sum_range_succ, Finset.sum_range_one,
      zero_pow (by omega)]
    simp
    rfl
  | succ k hk ih =>
    have hsq : ∀ r, (2 ^ k + r) ^ (j + j) ≡ r ^ (j + j) [MOD 2 ^ (k + 1)] := by
      intro r
      have h2 : (2 ^ k + r) ^ 2 ≡ r ^ 2 [MOD 2 ^ (k + 1)] := by
        have : (2 ^ k + r) ^ 2 = r ^ 2 + 2 ^ (k + 1) * (r + 2 ^ (k - 1)) := by
          obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          simp only [Nat.add_sub_cancel]; ring
        rw [this]; exact Nat.add_mul_mod_self_left _ _ _
      have := h2.pow j
      rw [← pow_mul, ← pow_mul, show 2 * j = j + j by ring] at this
      exact this
    have hsum : ∑ r ∈ range (2 ^ k), (2 ^ k + r) ^ (j + j)
        ≡ ∑ r ∈ range (2 ^ k), r ^ (j + j) [MOD 2 ^ (k + 1)] := by
      unfold Nat.ModEq
      rw [Finset.sum_nat_mod]
      conv_rhs => rw [Finset.sum_nat_mod]
      congr 1
      exact Finset.sum_congr rfl (fun r _ => hsq r)
    rw [show 2 ^ (k + 1) = 2 ^ k + 2 ^ k by ring, Finset.sum_range_add]
    rw [show 2 ^ k + 2 ^ k = 2 ^ (k + 1) by ring]
    have h3 := Nat.ModEq.mul_left' 2 ih
    rw [show 2 * 2 ^ k = 2 ^ (k + 1) by ring,
      show 2 * 2 ^ (k - 1) = 2 ^ (k + 1 - 1) by
        rw [← pow_succ']; congr 1; omega] at h3
    calc _ ≡ ∑ r ∈ range (2 ^ k), r ^ (j + j) + ∑ r ∈ range (2 ^ k), r ^ (j + j)
          [MOD 2 ^ (k + 1)] := Nat.ModEq.add_left _ hsum
      _ = 2 * ∑ r ∈ range (2 ^ k), r ^ (j + j) := by ring
      _ ≡ _ [MOD 2 ^ (k + 1)] := h3

/-- If `x^m ≡ 2^(k-1) (mod 2^k)` with `k ≥ 2`, `m ≥ 1`, then `m + 1 ≤ k`.
(`x` is even, so `2^m ∣ x^m`; if `m ≥ k` then `2^k ∣ 2^(k-1)`.) -/
theorem le_of_pow_modEq_two_pow {x m k : ℕ} (hk : 2 ≤ k) (_hm : 1 ≤ m)
    (h : x ^ m ≡ 2 ^ (k - 1) [MOD 2 ^ k]) : m + 1 ≤ k := by
  by_contra hc
  have hkm : k ≤ m := by omega
  have h2 : 2 ∣ x := by
    have hmod : x ^ m ≡ 2 ^ (k - 1) [MOD 2] := h.of_dvd (dvd_pow_self 2 (by omega))
    have : 2 ∣ 2 ^ (k - 1) := dvd_pow_self 2 (by omega)
    exact Nat.prime_two.dvd_of_dvd_pow ((Nat.ModEq.dvd_iff hmod (dvd_refl 2)).2 this)
  have hx : 2 ^ k ∣ x ^ m := (pow_dvd_pow 2 hkm).trans (pow_dvd_pow_of_dvd h2 m)
  have h4 : 2 ^ k ∣ 2 ^ (k - 1) := (Nat.ModEq.dvd_iff h (dvd_refl _)).1 hx
  have h5 := Nat.le_of_dvd (by positivity) h4
  have h6 : 2 ^ (k - 1) < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

/-! ## Lemma 1 (m odd) -/

/-- If `X ≡ 2^(k-1) (mod 2^k)` with `k ≥ 1`, then `2^k ∤ X`. -/
theorem not_dvd_of_modEq_half {X k : ℕ} (hk : 1 ≤ k) (h : X ≡ 2 ^ (k - 1) [MOD 2 ^ k]) :
    ¬ 2 ^ k ∣ X := by
  intro hX
  have h4 : 2 ^ k ∣ 2 ^ (k - 1) := (Nat.ModEq.dvd_iff h (dvd_refl _)).1 hX
  have h5 := Nat.le_of_dvd (by positivity) h4
  have h6 : 2 ^ (k - 1) < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

/-- Fact A + Lemma T: for even `m ≥ 1`, `k ≥ 1`, odd `d`, the sum of `m`-th powers of
`2^k · d` consecutive integers is `≡ 2^(k-1) (mod 2^k)`. -/
theorem sum_block_two_pow (a k d m : ℕ) (hm : Even m) (hm1 : 1 ≤ m) (hk : 1 ≤ k)
    (hd : Odd d) :
    ∑ i ∈ range (2 ^ k * d), (a + i) ^ m ≡ 2 ^ (k - 1) [MOD 2 ^ k] := by
  have h1 := sum_consec_pow_modEq a (2 ^ k) d m
  have h2 := (sum_range_pow_two_pow m k hm hm1 hk).mul_left d
  obtain ⟨e, rfl⟩ := hd
  have h3 : (2 * e + 1) * 2 ^ (k - 1) ≡ 2 ^ (k - 1) [MOD 2 ^ k] := by
    have : (2 * e + 1) * 2 ^ (k - 1) = 2 ^ (k - 1) + 2 ^ k * e := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; ring
    rw [this]; exact Nat.add_mul_mod_self_left _ _ _
  exact h1.trans (h2.trans h3)

/-- Pairing `i ↔ b-1-i`: for odd `m`, `(2a+b-1) ∣ 2·∑_{i<b} (a+i)^m`. -/
theorem dvd_two_mul_sum_of_odd (a b m : ℕ) (hm : Odd m) :
    (2 * a + b - 1) ∣ 2 * ∑ i ∈ range b, (a + i) ^ m := by
  have hr := Finset.sum_range_reflect (fun i => (a + i) ^ m) b
  rw [two_mul (∑ i ∈ range b, (a + i) ^ m)]
  nth_rewrite 2 [← hr]
  rw [← Finset.sum_add_distrib]
  refine Finset.dvd_sum (fun i hi => ?_)
  have hi := Finset.mem_range.1 hi
  have := hm.nat_add_dvd_pow_add_pow (a + i) (a + (b - 1 - i))
  rwa [show a + i + (a + (b - 1 - i)) = 2 * a + b - 1 by omega] at this

/-- For odd `m` and odd `u`, `u ∣ ∑_{r<u} r^m`
(from `dvd_two_mul_sum_of_odd` with `a = 1`, `b = u - 1`). -/
theorem dvd_sum_range_pow_of_odd (u m : ℕ) (hm : Odd m) (hu : Odd u) :
    u ∣ ∑ r ∈ range u, r ^ m := by
  obtain ⟨e, rfl⟩ := hu
  have h := dvd_two_mul_sum_of_odd 1 (2 * e) m hm
  rw [show 2 * 1 + 2 * e - 1 = 2 * e + 1 by omega] at h
  rw [Finset.sum_range_succ', zero_pow (by have := hm.pos; omega), add_zero]
  have e2 : ∑ i ∈ range (2 * e), (i + 1) ^ m = ∑ i ∈ range (2 * e), (1 + i) ^ m :=
    Finset.sum_congr rfl (fun i _ => by rw [add_comm])
  rw [e2]
  exact (Odd.coprime_two_right ⟨e, rfl⟩).dvd_of_dvd_mul_left h

/-- **Lemma 1**: the theorem for odd `m`. -/
theorem lemma1 (n u m t : ℕ) (hu : 2 ≤ u) (hm : Odd m) :
    ∑ i ∈ Icc 1 u, (n + i) ^ m ≠ 2 ^ t := by
  intro hS
  rcases Nat.even_or_odd u with ⟨v, hv⟩ | hu'
  · have h := dvd_two_mul_sum_of_odd (n + 1) u m hm
    rw [← sum_Icc_eq_sum_range, hS, ← pow_succ'] at h
    have := eq_one_of_odd_dvd_two_pow (q := 2 * (n + 1) + u - 1) ⟨n + v, by omega⟩ h
    omega
  · have h1 := sum_consec_pow_modEq (n + 1) u 1 m
    rw [mul_one, one_mul, ← sum_Icc_eq_sum_range, hS] at h1
    have h2 := dvd_sum_range_pow_of_odd u m hm hu'
    have h3 : u ∣ 2 ^ t := (Nat.ModEq.dvd_iff h1 dvd_rfl).2 h2
    have := eq_one_of_odd_dvd_two_pow hu' h3
    omega

/-! ## Lemma 2 (m even ⇒ u odd) -/

/-- **Lemma 2**: for even `m ≥ 1`, if `S = 2^t` then `u` is odd. -/
theorem lemma2 (n u m t : ℕ) (hu : 2 ≤ u) (hm : Even m) (hm1 : 1 ≤ m)
    (hS : ∑ i ∈ Icc 1 u, (n + i) ^ m = 2 ^ t) : Odd u := by
  by_contra hodd
  have hev : Even u := Nat.not_odd_iff_even.1 hodd
  obtain ⟨k, d, hd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (n := u) (by omega)
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · rw [pow_zero, one_mul] at hev
      exact absurd hev (Nat.not_even_iff_odd.2 hd)
    · exact h
  have hmod := sum_block_two_pow (n + 1) k d m hm hm1 hk hd
  rw [← sum_Icc_eq_sum_range, hS] at hmod
  have hlt := lt_sum n (2 ^ k * d) m hu hm1
  rw [hS] at hlt
  have htk : t < k := by
    by_contra h
    exact not_dvd_of_modEq_half hk hmod (pow_dvd_pow 2 (not_lt.mp h))
  have : 2 ^ t < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) htk
  have : 2 ^ k ≤ 2 ^ k * d := Nat.le_mul_of_pos_right _ hd.pos
  omega

/-! ## Lemma 3 (m even, odd prime `p ∣ u`) -/

/-- Power sums over `ZMod p`: for `m ≥ 1`,
`∑_{r<p} r^m ≡ -1` if `(p-1) ∣ m`, else `0` (mod `p`).
Should follow from `FiniteField.sum_pow_units`. -/
theorem sum_range_pow_mod_prime (p m : ℕ) [Fact p.Prime] (hm : 1 ≤ m) :
    ((∑ r ∈ range p, r ^ m : ℕ) : ZMod p) = if (p - 1) ∣ m then -1 else 0 := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hval : ∀ a : (ZMod p)ˣ, (a : ZMod p).val ≠ 0 := fun a => by
    rw [ZMod.val_ne_zero]; exact a.ne_zero
  have key : ∑ i ∈ range (p - 1), ((i + 1 : ℕ) : ZMod p) ^ m
      = ∑ x : (ZMod p)ˣ, ((x : ZMod p) ^ m) := by
    symm
    refine Finset.sum_bij (fun a _ => (a : ZMod p).val - 1) ?_ ?_ ?_ ?_
    · intro a _
      have h1 := hval a
      have h2 := ZMod.val_lt (a : ZMod p)
      rw [Finset.mem_range]; omega
    · intro a _ b _ h
      have h1 := hval a
      have h2 := hval b
      exact Units.ext (ZMod.val_injective p (by omega))
    · intro i hi
      rw [Finset.mem_range] at hi
      have hv : ((i + 1 : ℕ) : ZMod p).val = i + 1 := ZMod.val_natCast_of_lt (by omega)
      have hne : ((i + 1 : ℕ) : ZMod p) ≠ 0 := by
        intro h; rw [h, ZMod.val_zero] at hv; omega
      exact ⟨Units.mk0 _ hne, Finset.mem_univ _, by simp only [Units.val_mk0, hv]; omega⟩
    · intro a _
      have h1 := hval a
      rw [show (a : ZMod p).val - 1 + 1 = (a : ZMod p).val by omega, ZMod.natCast_zmod_val]
  have hr : range p = range (p - 1 + 1) := by congr 1; omega
  push_cast
  rw [hr, Finset.sum_range_succ', key, FiniteField.sum_pow_units, ZMod.card]
  simp [zero_pow (by omega : m ≠ 0)]

/-- **Lemma 3**: for even `m ≥ 1`, if `S = 2^t` and `p` is an odd prime dividing `u`,
then `(p-1) ∣ m` and `p² ∤ u`. -/
theorem lemma3 (n u m t p : ℕ) (_hm : Even m) (hm1 : 1 ≤ m)
    (hS : ∑ i ∈ Icc 1 u, (n + i) ^ m = 2 ^ t)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpu : p ∣ u) :
    (p - 1) ∣ m ∧ ¬ p ^ 2 ∣ u := by
  have := Fact.mk hp
  obtain ⟨v, rfl⟩ := hpu
  have h1 := sum_consec_pow_modEq (n + 1) p v m
  rw [← sum_Icc_eq_sum_range, hS, ← ZMod.natCast_eq_natCast_iff, Nat.cast_mul,
    sum_range_pow_mod_prime p m hm1] at h1
  have h2 : ((2 ^ t : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h))
  split_ifs at h1 with hd
  · refine ⟨hd, ?_⟩
    rintro ⟨w, hw⟩
    have hv : v = p * w := Nat.eq_of_mul_eq_mul_left hp.pos (by rw [hw]; ring)
    apply h2
    rw [h1, hv]
    push_cast
    simp
  · exact absurd (by rw [h1, mul_zero]) h2

/-! ## Key lemma (m even, u odd): `u ≥ 2^(m+1) - 1` -/

/-- Key lemma, case `u ≡ 1 (mod 4)`: `2^(m+1) + 1 ≤ u`. -/
theorem key_mod_four_eq_one (n u m t : ℕ) (hu : 2 ≤ u) (hm : Even m) (hm1 : 1 ≤ m)
    (hu4 : u % 4 = 1) (hS : ∑ i ∈ Icc 1 u, (n + i) ^ m = 2 ^ t) :
    2 ^ (m + 1) + 1 ≤ u := by
  obtain ⟨k, d, hd, hkd⟩ := Nat.exists_eq_two_pow_mul_odd (n := u - 1) (by omega)
  have hk : 2 ≤ k := by
    obtain ⟨e, rfl⟩ := hd
    by_contra h
    interval_cases k <;> simp only [pow_zero, pow_one, one_mul] at hkd <;> omega
  have hblock := sum_block_two_pow (n + 1) k d m hm hm1 (by omega) hd
  rw [← hkd] at hblock
  have hsplit : ∑ i ∈ Icc 1 u, (n + i) ^ m
      = ∑ i ∈ range (u - 1), (n + 1 + i) ^ m + (n + u) ^ m := by
    rw [sum_Icc_eq_sum_range]
    obtain ⟨w, rfl⟩ : ∃ w, u = w + 1 := ⟨u - 1, by omega⟩
    rw [Finset.sum_range_succ, Nat.add_sub_cancel]
    congr 2
    ring
  have hlt := lt_sum n u m hu hm1
  rw [hS] at hlt
  have hdk : 2 ^ k ≤ 2 ^ k * d := Nat.le_mul_of_pos_right _ hd.pos
  have h2k : 2 ^ k ∣ 2 ^ t := two_pow_dvd_of_le (by omega)
  rw [hsplit] at hS
  have h0 : ∑ i ∈ range (u - 1), (n + 1 + i) ^ m + (n + u) ^ m ≡ 0 [MOD 2 ^ k] := by
    rw [hS]; exact Nat.modEq_zero_iff_dvd.2 h2k
  have e : 2 ^ (k - 1) + 2 ^ (k - 1) = 2 ^ k := by
    rw [← two_mul, ← pow_succ']; congr 1; omega
  have h3 : 2 ^ (k - 1) + (n + u) ^ m ≡ 2 ^ (k - 1) + 2 ^ (k - 1) [MOD 2 ^ k] := by
    rw [e]
    calc 2 ^ (k - 1) + (n + u) ^ m
        ≡ ∑ i ∈ range (u - 1), (n + 1 + i) ^ m + (n + u) ^ m [MOD 2 ^ k] :=
          Nat.ModEq.add_right _ hblock.symm
      _ ≡ 0 [MOD 2 ^ k] := h0
      _ ≡ 2 ^ k [MOD 2 ^ k] := (Nat.modEq_zero_iff_dvd.2 dvd_rfl).symm
  have h4 := Nat.ModEq.add_left_cancel' _ h3
  have h5 := le_of_pow_modEq_two_pow hk hm1 h4
  have h6 : 2 ^ (m + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h5
  omega

/-- Key lemma, case `u ≡ 3 (mod 4)`: `2^(m+1) ≤ u + 1`. -/
theorem key_mod_four_eq_three (n u m t : ℕ) (hu : 2 ≤ u) (hm : Even m) (hm1 : 1 ≤ m)
    (hu4 : u % 4 = 3) (hS : ∑ i ∈ Icc 1 u, (n + i) ^ m = 2 ^ t) :
    2 ^ (m + 1) ≤ u + 1 := by
  obtain ⟨k, d, hd, hkd⟩ := Nat.exists_eq_two_pow_mul_odd (n := u + 1) (by omega)
  have hk : 2 ≤ k := by
    obtain ⟨e, rfl⟩ := hd
    by_contra h
    interval_cases k <;> simp only [pow_zero, pow_one, one_mul] at hkd <;> omega
  have hblock := sum_block_two_pow (n + 1) k d m hm hm1 (by omega) hd
  rw [← hkd, Finset.sum_range_succ, ← sum_Icc_eq_sum_range, hS] at hblock
  have hlt := lt_sum n u m hu hm1
  rw [hS] at hlt
  have hdk : 2 ^ k ≤ 2 ^ k * d := Nat.le_mul_of_pos_right _ hd.pos
  have h2k : 2 ^ k ∣ 2 ^ t := two_pow_dvd_of_le (by omega)
  have h0 : 0 ≡ 2 ^ t [MOD 2 ^ k] := (Nat.modEq_zero_iff_dvd.2 h2k).symm
  have h4 : (n + 1 + u) ^ m ≡ 2 ^ (k - 1) [MOD 2 ^ k] := by
    have := (Nat.ModEq.add_right ((n + 1 + u) ^ m) h0).trans hblock
    rwa [zero_add] at this
  have h5 := le_of_pow_modEq_two_pow hk hm1 h4
  have h6 : 2 ^ (m + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h5
  omega

/-- **Key lemma**: for even `m ≥ 1` and odd `u ≥ 2`, if `S = 2^t` then `2^(m+1) ≤ u + 1`. -/
theorem key_lemma (n u m t : ℕ) (hu : 2 ≤ u) (hm : Even m) (hm1 : 1 ≤ m)
    (huo : Odd u) (hS : ∑ i ∈ Icc 1 u, (n + i) ^ m = 2 ^ t) :
    2 ^ (m + 1) ≤ u + 1 := by
  have h2 := Nat.odd_iff.1 huo
  rcases (by omega : u % 4 = 1 ∨ u % 4 = 3) with h | h
  · have := key_mod_four_eq_one n u m t hu hm hm1 h hS
    omega
  · exact key_mod_four_eq_three n u m t hu hm hm1 h hS

/-! ## Closing (m even): `u ∣ 2^m - 1` -/

/-- Fermat: an odd prime `p` with `(p-1) ∣ m` divides `2^m - 1`. -/
theorem prime_dvd_two_pow_sub_one {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (h : (p - 1) ∣ m) :
    p ∣ 2 ^ m - 1 := by
  have := Fact.mk hp
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h1 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at h1
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h1)
  obtain ⟨c, rfl⟩ := h
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow]
  push_cast
  rw [pow_mul, ZMod.pow_card_sub_one_eq_one h2, one_pow, sub_self]

/-- A squarefree number divides `N` as soon as each of its prime factors does. -/
theorem dvd_of_squarefree_of_prime_dvd {u N : ℕ} (hu : Squarefree u)
    (h : ∀ p, p.Prime → p ∣ u → p ∣ N) : u ∣ N := by
  rw [← Nat.prod_primeFactors_of_squarefree hu]
  exact Finset.prod_primes_dvd _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime)
    (fun p hp => h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))

/-- **Closing**: for even `m ≥ 1` and odd `u`, if `S = 2^t` then `u ∣ 2^m - 1`.
(By Lemma 3, `u` is squarefree and each prime factor `p` has `(p-1) ∣ m`, hence `p ∣ 2^m - 1`.) -/
theorem dvd_two_pow_sub_one (n u m t : ℕ) (hm : Even m) (hm1 : 1 ≤ m) (huo : Odd u)
    (hS : ∑ i ∈ Icc 1 u, (n + i) ^ m = 2 ^ t) :
    u ∣ 2 ^ m - 1 := by
  have hu2 := Nat.odd_iff.1 huo
  have hne2 : ∀ p, p ∣ u → p ≠ 2 := by
    rintro p ⟨w, hw⟩ rfl
    omega
  apply dvd_of_squarefree_of_prime_dvd
  · rw [Nat.squarefree_iff_prime_squarefree]
    rintro p hp ⟨w, hw⟩
    have hp2 := hne2 p ⟨p * w, by rw [hw]; ring⟩
    exact (lemma3 n u m t p hm hm1 hS hp hp2 ⟨p * w, by rw [hw]; ring⟩).2
      ⟨w, by rw [hw]; ring⟩
  · intro p hp hpu
    have hp2 := hne2 p hpu
    exact prime_dvd_two_pow_sub_one hp hp2 (lemma3 n u m t p hm hm1 hS hp hp2 hpu).1

end Mo348186

open Mo348186 in
theorem sum_consecutive_pow_ne_two_pow
    (n u m t : ℕ) (hu : 2 ≤ u) (hm : 1 ≤ m) :
    ∑ i ∈ Finset.Icc 1 u, (n + i) ^ m ≠ 2 ^ t := by
  rcases Nat.even_or_odd m with he | ho
  · intro hS
    have huo : Odd u := lemma2 n u m t hu he hm hS
    have hkey : 2 ^ (m + 1) ≤ u + 1 := key_lemma n u m t hu he hm huo hS
    have hdvd : u ∣ 2 ^ m - 1 := dvd_two_pow_sub_one n u m t he hm huo hS
    have hpos : 0 < 2 ^ m - 1 := by
      have : 2 ≤ 2 ^ m := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
      omega
    have hle : u ≤ 2 ^ m - 1 := Nat.le_of_dvd hpos hdvd
    rw [pow_succ] at hkey
    omega
  · exact lemma1 n u m t hu ho
