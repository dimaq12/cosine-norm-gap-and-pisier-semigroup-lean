/-
Copyright (c) 2026 Dmitry Serikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# The zero-`3/2` law for cosine sequences

Let `A` be a real normed algebra (not necessarily complete, not necessarily commutative, no
assumption on the norm of `1`), let `a : A` and let `Cₙ = Tₙ(a)`, where `Tₙ` is the `n`-th Chebyshev
polynomial of the first kind.

* If `‖1 - C_{2^k}‖ ≤ q` for all `k ≥ 0` with a fixed `q < 3/2`, then `a = 1`
  (`eq_one_of_dyadic_bound`). A finite, quantitative version is `norm_one_sub_le_pow_mul`.
* In terms of suprema: `sup_k ‖1 - C_{2^k}‖ < 3/2` if and only if `a = 1`, and
  `sup_{n ≥ 1} ‖1 - Cₙ‖ < 3/2` if and only if `a = 1`.
* The constant is optimal in every real normed algebra with `‖1‖ = 1`: for `a = -1/2` the greatest
  value of `‖1 - Cₙ‖`, `n ≥ 1`, is exactly `3/2`, and it is attained already at `n = 1` and at
  every `n = 2^k`. Thus the strict inequality cannot be replaced by a non-strict one.

The proof only uses the identity `4 (1 - x) = (1 - T₂(x)) + 2 (1 - x)²`.
-/

open Polynomial Filter Topology
open scoped ENNReal

namespace CosineNormGapAndPisier.CosineSequenceThreeHalves

section Algebra

variable {A : Type*} [Ring A]

/-- The duplication formula `T_{2n}(a) = 2 Tₙ(a)² - 1` in an arbitrary ring. -/
theorem aeval_T_two_mul (a : A) (n : ℤ) :
    aeval a (Chebyshev.T ℤ (2 * n)) = 2 * aeval a (Chebyshev.T ℤ n) ^ 2 - 1 := by
  have h2 (b : A) : aeval b (2 : ℤ[X]) = (2 : A) := map_ofNat _ 2
  rw [Chebyshev.T_mul, aeval_comp, Chebyshev.T_two, map_sub, map_mul, map_pow, map_one, aeval_X, h2]

private theorem aeval_T_one_add_nat (x : A) (hx : x * x = 0) (n : ℕ) :
    aeval (1 + x) (Chebyshev.T ℤ (n : ℤ)) = 1 + ((n : ℤ) ^ 2) • x ∧
      aeval (1 + x) (Chebyshev.T ℤ ((n : ℤ) + 1)) = 1 + (((n : ℤ) + 1) ^ 2) • x := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h0, h1⟩ := ih
    refine ⟨by push_cast; exact h1, ?_⟩
    have e : (((n + 1 : ℕ) : ℤ) + 1) = (n : ℤ) + 2 := by push_cast; ring
    rw [e, Chebyshev.T_add_two, map_sub, map_mul, map_mul, h0, h1, aeval_X]
    have h2 : aeval (1 + x) (2 : ℤ[X]) = (2 : A) := map_ofNat _ 2
    rw [h2, mul_assoc, two_mul]
    simp only [add_mul, mul_add, mul_smul_comm, hx, one_mul, mul_one]
    module

/-- If `x² = 0`, then `Tₙ(1 + x) = 1 + n² x`. Thus non-trivial unipotent elements generate
unbounded cosine sequences in a real normed algebra. -/
theorem aeval_T_one_add_of_mul_self_eq_zero (x : A) (hx : x * x = 0) (n : ℤ) :
    aeval (1 + x) (Chebyshev.T ℤ n) = 1 + (n ^ 2) • x := by
  rw [← Chebyshev.T_natAbs, (aeval_T_one_add_nat x hx _).1, Int.natAbs_sq]

end Algebra

section Norm

variable {A : Type*} [SeminormedRing A] [NormedAlgebra ℝ A]

/-- The basic doubling inequality: `2 (2 - ‖1 - x‖) ‖1 - x‖ ≤ ‖1 - T₂(x)‖`. -/
theorem doubling_inequality (x : A) :
    2 * (2 - ‖1 - x‖) * ‖1 - x‖ ≤ ‖1 - (2 * x ^ 2 - 1)‖ := by
  have h4 : (4 : ℝ) • (1 - x) = (4 : A) * (1 - x) := by
    rw [Algebra.smul_def, map_ofNat]
  have h2 : (2 : ℝ) • ((1 - x) * (1 - x)) = (2 : A) * ((1 - x) * (1 - x)) := by
    rw [Algebra.smul_def, map_ofNat]
  have key : (4 : ℝ) • (1 - x) = (1 - (2 * x ^ 2 - 1)) + (2 : ℝ) • ((1 - x) * (1 - x)) := by
    rw [h4, h2]; noncomm_ring
  have hn := congrArg norm key
  rw [norm_smul] at hn
  have h3 := norm_add_le (1 - (2 * x ^ 2 - 1)) ((2 : ℝ) • ((1 - x) * (1 - x)))
  rw [← hn, norm_smul] at h3
  have h5 := norm_mul_le (1 - x) (1 - x)
  norm_num at h3
  nlinarith

/-- For `q < 3/2` the contraction factor `1 / (2 (2 - q))` is positive and less than one. -/
theorem factor_pos_lt_one {q : ℝ} (hq : q < 3 / 2) :
    0 < 1 / (2 * (2 - q)) ∧ 1 / (2 * (2 - q)) < 1 := by
  have h : 1 < 2 * (2 - q) := by linarith
  exact ⟨by positivity, (div_lt_one (by linarith)).2 h⟩

/-- Quantitative form of the law: if `‖1 - T_{2^k}(a)‖ ≤ q < 3/2` for `k < K`, then
`‖1 - a‖ ≤ (2 (2 - q))^{-K} ‖1 - T_{2^K}(a)‖`. -/
theorem norm_one_sub_le_pow_mul (a : A) {q : ℝ} (hq : q < 3 / 2) (K : ℕ)
    (h : ∀ k < K, ‖1 - aeval a (Chebyshev.T ℤ (2 ^ k))‖ ≤ q) :
    ‖1 - a‖ ≤ (1 / (2 * (2 - q))) ^ K * ‖1 - aeval a (Chebyshev.T ℤ (2 ^ K))‖ := by
  induction K with
  | zero => simp
  | succ K ih =>
    refine (ih fun k hk => h k (by omega)).trans ?_
    rw [pow_succ, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (factor_pos_lt_one hq).1.le K)
    have hd := doubling_inequality (aeval a (Chebyshev.T ℤ (2 ^ K)))
    rw [← aeval_T_two_mul, ← pow_succ'] at hd
    have hK := h K (by omega)
    have h0 := norm_nonneg (1 - aeval a (Chebyshev.T ℤ (2 ^ K)))
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by linarith)]
    nlinarith

/-- An extended real below `3/2` is bounded by a real number below `3/2`. -/
theorem exists_real_of_lt_three_halves {x : ℝ≥0∞} (hx : x < 3 / 2) :
    ∃ q : ℝ, q < 3 / 2 ∧ ENNReal.ofReal q = x := by
  have hne : x ≠ ∞ := hx.ne_top
  refine ⟨x.toReal, ?_, ENNReal.ofReal_toReal hne⟩
  have h := (ENNReal.toReal_lt_toReal hne (by finiteness)).2 hx
  simpa using h

end Norm

section Law

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- **Zero-`3/2` law for cosine sequences.** In a real normed algebra, if `‖1 - T_{2^k}(a)‖ ≤ q` for
every `k ≥ 0`, with a fixed `q < 3/2`, then `a = 1`. Only the indices `2^k` are used. -/
theorem eq_one_of_dyadic_bound (a : A) {q : ℝ} (hq : q < 3 / 2)
    (h : ∀ k : ℕ, ‖1 - aeval a (Chebyshev.T ℤ (2 ^ k))‖ ≤ q) : a = 1 := by
  obtain ⟨h0, h1⟩ := factor_pos_lt_one hq
  have hlim : Tendsto (fun K : ℕ => (1 / (2 * (2 - q))) ^ K * q) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).mul_const q
  have hle : ‖1 - a‖ ≤ 0 := ge_of_tendsto' hlim fun K =>
    (norm_one_sub_le_pow_mul a hq K fun k _ => h k).trans
      (mul_le_mul_of_nonneg_left (h K) (pow_nonneg h0.le K))
  exact (sub_eq_zero.1 (norm_le_zero_iff.1 hle)).symm

/-- The zero-`3/2` law with a bound for all indices `n ≥ 1`. -/
theorem eq_one_of_bound (a : A) {q : ℝ} (hq : q < 3 / 2)
    (h : ∀ n : ℕ, 1 ≤ n → ‖1 - aeval a (Chebyshev.T ℤ n)‖ ≤ q) : a = 1 :=
  eq_one_of_dyadic_bound a hq fun k => by
    simpa using h (2 ^ k) Nat.one_le_two_pow

/-- `sup_{k ≥ 0} ‖1 - T_{2^k}(a)‖ < 3/2` if and only if `a = 1`. The supremum is taken in `[0, ∞]`,
so no boundedness is presupposed. -/
theorem iSup_dyadic_lt_iff (a : A) :
    ⨆ k : ℕ, ‖1 - aeval a (Chebyshev.T ℤ (2 ^ k))‖ₑ < 3 / 2 ↔ a = 1 := by
  constructor
  · intro h
    obtain ⟨q, hq, hx⟩ := exists_real_of_lt_three_halves h
    have hb (k : ℕ) : ‖1 - aeval a (Chebyshev.T ℤ (2 ^ k))‖ₑ ≤ ENNReal.ofReal q :=
      hx ▸ le_iSup (fun k : ℕ => ‖1 - aeval a (Chebyshev.T ℤ (2 ^ k))‖ₑ) k
    refine eq_one_of_dyadic_bound a (q := max q 0) (max_lt hq (by norm_num)) fun k => ?_
    have := hb k
    rw [← ofReal_norm] at this
    rcases ENNReal.ofReal_le_ofReal_iff'.1 this with h1 | h1
    · exact h1.trans (le_max_left _ _)
    · exact h1.trans (le_max_right _ _)
  · rintro rfl
    have h (n : ℤ) : aeval (1 : A) (Chebyshev.T ℤ n) = 1 := by
      simpa using aeval_T_one_add_of_mul_self_eq_zero (0 : A) (by simp) n
    simp [h]

/-- `sup_{n ≥ 1} ‖1 - Tₙ(a)‖ < 3/2` if and only if `a = 1`; the supremum is taken in `[0, ∞]`. -/
theorem iSup_lt_iff (a : A) :
    ⨆ n : ℕ, ‖1 - aeval a (Chebyshev.T ℤ (n + 1))‖ₑ < 3 / 2 ↔ a = 1 := by
  constructor
  · intro h
    refine (iSup_dyadic_lt_iff a).1 (lt_of_le_of_lt (iSup_le fun k => ?_) h)
    refine le_trans (le_of_eq ?_)
      (le_iSup (fun n : ℕ => ‖1 - aeval a (Chebyshev.T ℤ (n + 1))‖ₑ) (2 ^ k - 1))
    have : (((2 ^ k - 1 : ℕ) : ℤ) + 1) = 2 ^ k := by
      rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
    simp only [this]
  · rintro rfl
    have h (n : ℤ) : aeval (1 : A) (Chebyshev.T ℤ n) = 1 := by
      simpa using aeval_T_one_add_of_mul_self_eq_zero (0 : A) (by simp) n
    simp [h]

end Law

section Sharpness

private theorem eval_neg_half_aux (m : ℕ) :
    (Chebyshev.T ℝ (3 * m : ℤ)).eval (-1 / 2) = 1 ∧
      (Chebyshev.T ℝ (3 * m + 1 : ℤ)).eval (-1 / 2) = -1 / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨h0, h1⟩ := ih
    have h2 : (Chebyshev.T ℝ (3 * m + 2 : ℤ)).eval (-1 / 2) = -1 / 2 := by
      rw [Chebyshev.T_add_two]; simp only [eval_sub, eval_mul, eval_X, eval_ofNat, h0, h1]; norm_num
    have h3 : (Chebyshev.T ℝ (3 * m + 1 + 2 : ℤ)).eval (-1 / 2) = 1 := by
      rw [Chebyshev.T_add_two, show (3 * m + 1 + 1 : ℤ) = 3 * m + 2 by ring]
      simp only [eval_sub, eval_mul, eval_X, eval_ofNat, h2, h1]; norm_num
    have h4 : (Chebyshev.T ℝ (3 * m + 2 + 2 : ℤ)).eval (-1 / 2) = -1 / 2 := by
      rw [Chebyshev.T_add_two, show (3 * m + 2 + 1 : ℤ) = 3 * m + 1 + 2 by ring]
      simp only [eval_sub, eval_mul, eval_X, eval_ofNat, h2, h3]; norm_num
    constructor
    · rw [show (3 * ((m + 1 : ℕ) : ℤ)) = 3 * m + 1 + 2 by push_cast; ring, h3]
    · rw [show (3 * ((m + 1 : ℕ) : ℤ) + 1) = 3 * m + 2 + 2 by push_cast; ring, h4]

/-- The cosine sequence generated by `-1/2` has period three: `Tₙ(-1/2)` equals `1` if `3 ∣ n` and
`-1/2` otherwise. -/
theorem eval_T_neg_half (n : ℕ) :
    (Chebyshev.T ℝ n).eval (-1 / 2) = if 3 ∣ n then 1 else -1 / 2 := by
  obtain ⟨h0, h1⟩ := eval_neg_half_aux (n / 3)
  have h2 : (Chebyshev.T ℝ (3 * (n / 3 : ℕ) + 2 : ℤ)).eval (-1 / 2) = -1 / 2 := by
    rw [Chebyshev.T_add_two]; simp only [eval_sub, eval_mul, eval_X, h0, h1, eval_ofNat]; norm_num
  have hlt := Nat.mod_lt n (show 0 < 3 by norm_num)
  have hdiv := Nat.div_add_mod n 3
  have hcase : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hcase with h | h | h
  · rw [ite_eq_left (Nat.dvd_of_mod_eq_zero h),
      show (n : ℤ) = 3 * (n / 3 : ℕ) by exact_mod_cast (by omega : n = 3 * (n / 3)), h0]
  · rw [ite_eq_right (by omega),
      show (n : ℤ) = 3 * (n / 3 : ℕ) + 1 by exact_mod_cast (by omega : n = 3 * (n / 3) + 1), h1]
  · rw [ite_eq_right (by omega),
      show (n : ℤ) = 3 * (n / 3 : ℕ) + 2 by exact_mod_cast (by omega : n = 3 * (n / 3) + 2), h2]

variable (A : Type*) [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A]

/-- In every real normed algebra with `‖1‖ = 1`, the norms `‖1 - Tₙ(-1/2)‖` are `0` if `3 ∣ n` and
`3/2` otherwise. -/
theorem norm_one_sub_T_neg_half (n : ℕ) :
    ‖1 - aeval (algebraMap ℝ A (-1 / 2)) (Chebyshev.T ℤ n)‖ = if 3 ∣ n then 0 else 3 / 2 := by
  have h : aeval (algebraMap ℝ A (-1 / 2)) (Chebyshev.T ℤ n)
      = algebraMap ℝ A ((Chebyshev.T ℝ n).eval (-1 / 2)) := by
    rw [aeval_algebraMap_apply, Chebyshev.aeval_T]
  rw [h, eval_T_neg_half, ← map_one (algebraMap ℝ A), ← map_sub, norm_algebraMap']
  split_ifs <;> norm_num

/-- **Optimality of `3/2`.** In every real normed algebra with `‖1‖ = 1`, for the element `-1/2` the
greatest value of `‖1 - Tₙ(-1/2)‖` over `n ≥ 1` is `3/2`. -/
theorem isGreatest_neg_half :
    IsGreatest (Set.range fun n : ℕ =>
      ‖1 - aeval (algebraMap ℝ A (-1 / 2)) (Chebyshev.T ℤ (n + 1))‖) (3 / 2) := by
  have h (n : ℕ) := norm_one_sub_T_neg_half A (n + 1)
  push_cast at h
  refine ⟨⟨0, by simpa using h 0⟩, ?_⟩
  rintro _ ⟨n, rfl⟩
  simp only [h]
  split_ifs <;> norm_num

/-- Along the powers of two the value `3/2` is attained at every index for the element `-1/2`. -/
theorem norm_one_sub_T_two_pow_neg_half (k : ℕ) :
    ‖1 - aeval (algebraMap ℝ A (-1 / 2)) (Chebyshev.T ℤ (2 ^ k))‖ = 3 / 2 := by
  have h := norm_one_sub_T_neg_half A (2 ^ k)
  rw [ite_eq_right fun hd => by
    have := Nat.prime_three.dvd_of_dvd_pow hd
    omega] at h
  simpa using h

/-- The non-strict version of the law fails in every real normed algebra with `‖1‖ = 1`: there is
`a ≠ 1` with `‖1 - Tₙ(a)‖ ≤ 3/2` for all `n`. -/
theorem exists_ne_one_of_nonstrict_bound :
    ∃ a : A, a ≠ 1 ∧ ∀ n : ℕ, ‖1 - aeval a (Chebyshev.T ℤ n)‖ ≤ 3 / 2 := by
  refine ⟨algebraMap ℝ A (-1 / 2), fun h => ?_, fun n => ?_⟩
  · have h1 := norm_one_sub_T_neg_half A 1
    rw [h] at h1
    norm_num at h1
  · rw [norm_one_sub_T_neg_half]
    split_ifs <;> norm_num

/-- The scalar case of `isGreatest_neg_half`: the greatest value of `|1 - Tₙ(-1/2)|`, `n ≥ 1`, is
`3/2`. -/
theorem isGreatest_abs_neg_half :
    IsGreatest (Set.range fun n : ℕ => |1 - (Chebyshev.T ℝ (n + 1)).eval (-1 / 2)|) (3 / 2) := by
  simpa [Real.norm_eq_abs] using isGreatest_neg_half ℝ

end Sharpness

end CosineNormGapAndPisier.CosineSequenceThreeHalves
