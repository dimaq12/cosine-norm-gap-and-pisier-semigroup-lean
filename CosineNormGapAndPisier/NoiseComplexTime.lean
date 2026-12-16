/-
Copyright (c) 2026 Dmitry Serikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CosineNormGapAndPisier.WalshPoissonSemigroup

/-!
# The noise operator at complex times, the number operator and its resolvent

The Walsh multiplier `noiseOperator ℂ ι Y r` of `WalshPoissonSemigroup` already accepts an
arbitrary complex parameter `r`. Substituting `r = exp (-z)` turns it into a one-parameter family
indexed by a complex time,

`noiseSemigroup ι Y z = ∑ S, exp (-z * |S|) • walshProjection ℂ Y S`,

which is entire in `z`, multiplicative in `z`, `2 π i`-periodic, contractive on the nonnegative
real axis, and agrees with `walshPoisson ℂ ι Y t` at `z = t` real.

The generator of the family is the **number operator**
`numberOperator ι Y = ∑ S, |S| • walshProjection ℂ Y S`, and for `0 < re λ` the Walsh multiplier
`resolvent ι Y λ = ∑ S, (λ + |S|)⁻¹ • walshProjection ℂ Y S` is a two-sided inverse of
`λ + numberOperator ι Y`.

Main results:
* `noiseSemigroup_eq_sum`, `noiseSemigroup_mul_walshProjection`: the family is the Walsh multiplier
  with symbol `exp (-z * |S|)`;
* `noiseSemigroup_add`, `noiseSemigroup_zero`, `noiseSemigroup_add_two_pi_mul_I`: the semigroup law
  in complex time, the value at `z = 0`, and `2 π i`-periodicity;
* `noiseSemigroup_ofReal`, `norm_noiseSemigroup_ofReal_le`: agreement with the Walsh–Poisson
  semigroup, and contractivity for `t ≥ 0`;
* `add_numberOperator_mul_resolvent`, `resolvent_mul_add_numberOperator`,
  `isUnit_add_numberOperator`, `inverse_add_numberOperator`: the resolvent as a Walsh multiplier;
* `blockIdentity_eq_sum` and `blockIdentity`: the factorisation
  `(1 - exp (-λ t) • P t) * R λ = ∫ u in 0..t, exp (-λ u) • P u`, in a purely algebraic levelwise
  form and in Bochner-integral form.

The Bochner-integral form is the only statement that needs `[CompleteSpace Y]`; everything else
holds for an arbitrary complex normed space `Y`.
-/

set_option maxSynthPendingDepth 3

open Finset

namespace CosineNormGapAndPisier.NoiseComplexTime

open WalshPoissonSemigroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-! ### The family at complex times -/

variable (ι Y) in
/-- The noise operator at complex time `z`: the Walsh multiplier with symbol `exp (-z) ^ |S|`. -/
noncomputable def noiseSemigroup (z : ℂ) : CubeFun ι Y →L[ℂ] CubeFun ι Y :=
  noiseOperator ℂ ι Y (Complex.exp (-z))

/-- The noise operator at complex time `z` is the Walsh multiplier with symbol `exp (-z |S|)`. -/
theorem noiseSemigroup_eq_sum (z : ℂ) :
    noiseSemigroup ι Y z = ∑ S : Finset ι, Complex.exp (-z * #S) • walshProjection ℂ Y S := by
  simp only [noiseSemigroup, noiseOperator]
  exact sum_congr rfl fun S _ => by rw [mul_comm, Complex.exp_nat_mul]

/-- The noise operator at complex time `z` multiplies the Walsh projection of `S` by
`exp (-z |S|)`. -/
theorem noiseSemigroup_mul_walshProjection (z : ℂ) (S : Finset ι) :
    noiseSemigroup ι Y z * walshProjection ℂ Y S
      = Complex.exp (-z * #S) • walshProjection ℂ Y S := by
  rw [noiseSemigroup, noiseOperator_mul_walshProjection, mul_comm, Complex.exp_nat_mul]

/-- The noise operator at complex time `z` multiplies the Walsh function of `S` by
`exp (-z |S|)`. -/
theorem noiseSemigroup_walshFunction (z : ℂ) (S : Finset ι) (y : Y) :
    noiseSemigroup ι Y z (walshFunction S y) = Complex.exp (-z * #S) • walshFunction S y := by
  rw [noiseSemigroup, noiseOperator_walshFunction, mul_comm, Complex.exp_nat_mul]

/-- At complex time zero the family is the identity. -/
@[simp] theorem noiseSemigroup_zero : noiseSemigroup ι Y 0 = 1 := by
  rw [noiseSemigroup, neg_zero, Complex.exp_zero, noiseOperator_one]

/-- **The semigroup law in complex time.** -/
theorem noiseSemigroup_add (z w : ℂ) :
    noiseSemigroup ι Y (z + w) = noiseSemigroup ι Y z * noiseSemigroup ι Y w := by
  rw [noiseSemigroup, noiseSemigroup, noiseSemigroup, noiseOperator_mul, ← Complex.exp_add,
    neg_add]

/-- The family at complex times commutes with itself. -/
theorem noiseSemigroup_commute (z w : ℂ) :
    Commute (noiseSemigroup ι Y z) (noiseSemigroup ι Y w) := by
  rw [Commute, SemiconjBy, ← noiseSemigroup_add, ← noiseSemigroup_add, add_comm]

/-- The family is `2 π i`-periodic, because the number operator has integral spectrum. -/
theorem noiseSemigroup_add_two_pi_mul_I (z : ℂ) :
    noiseSemigroup ι Y (z + 2 * Real.pi * Complex.I) = noiseSemigroup ι Y z := by
  have h : Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I)) = 1 := by
    have := Complex.exp_int_mul_two_pi_mul_I (-1)
    rw [show ((-1 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) = -(2 * (Real.pi : ℂ) * Complex.I) by
      push_cast; ring] at this
    exact this
  rw [noiseSemigroup, noiseSemigroup, neg_add, Complex.exp_add, h, mul_one]

/-- At a real time the family is the Walsh–Poisson semigroup. -/
theorem noiseSemigroup_ofReal (t : ℝ) : noiseSemigroup ι Y (t : ℂ) = walshPoisson ℂ ι Y t := by
  have h : Complex.exp (-(t : ℂ)) = ((Real.exp (-t) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp, Complex.ofReal_neg]
  rw [noiseSemigroup, walshPoisson, h]
  rfl

/-- **Contractivity for nonnegative real times.** -/
theorem norm_noiseSemigroup_ofReal_le {t : ℝ} (ht : 0 ≤ t) :
    ‖noiseSemigroup ι Y (t : ℂ)‖ ≤ 1 := by
  rw [noiseSemigroup_ofReal]
  exact norm_walshPoisson_le ht

/-! ### The number operator and its resolvent -/

variable (ι Y) in
/-- The number operator `∑ S, |S| • walshProjection ℂ Y S`, the generator of the family. -/
noncomputable def numberOperator : CubeFun ι Y →L[ℂ] CubeFun ι Y :=
  ∑ S : Finset ι, (#S : ℂ) • walshProjection ℂ Y S

variable (ι Y) in
/-- The resolvent of the number operator at `λ`: the Walsh multiplier with symbol
`(λ + |S|)⁻¹`. -/
noncomputable def resolvent (lam : ℂ) : CubeFun ι Y →L[ℂ] CubeFun ι Y :=
  ∑ S : Finset ι, (lam + #S)⁻¹ • walshProjection ℂ Y S

/-- On the open right half-plane `λ + n` never vanishes for a natural number `n`. -/
theorem add_natCast_ne_zero {lam : ℂ} (hlam : 0 < lam.re) (n : ℕ) : lam + (n : ℂ) ≠ 0 := by
  intro h
  have hre : (lam + (n : ℂ)).re = 0 := by rw [h, Complex.zero_re]
  rw [Complex.add_re, Complex.natCast_re] at hre
  have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

/-- The number operator multiplies the Walsh projection of `S` by `|S|`. -/
theorem numberOperator_mul_walshProjection (S : Finset ι) :
    numberOperator ι Y * walshProjection ℂ Y S = (#S : ℂ) • walshProjection ℂ Y S := by
  rw [numberOperator, Finset.sum_mul,
    Finset.sum_eq_single S (fun T _ hT => by
      rw [smul_mul_assoc, walshProjection_mul_of_ne hT, smul_zero])
      (fun h => absurd (mem_univ S) h),
    smul_mul_assoc, (walshProjection_idem S).eq]

/-- The Walsh projection of `S` is multiplied by `|S|` by the number operator on the right. -/
theorem walshProjection_mul_numberOperator (S : Finset ι) :
    walshProjection ℂ Y S * numberOperator ι Y = (#S : ℂ) • walshProjection ℂ Y S := by
  rw [numberOperator, Finset.mul_sum,
    Finset.sum_eq_single S (fun T _ hT => by
      rw [mul_smul_comm, walshProjection_mul_of_ne (Ne.symm hT), smul_zero])
      (fun h => absurd (mem_univ S) h),
    mul_smul_comm, (walshProjection_idem S).eq]

/-- **The resolvent is a right inverse of `λ + A`.** -/
theorem add_numberOperator_mul_resolvent {lam : ℂ} (hlam : 0 < lam.re) :
    (lam • (1 : CubeFun ι Y →L[ℂ] CubeFun ι Y) + numberOperator ι Y) * resolvent ι Y lam = 1 := by
  rw [resolvent, Finset.mul_sum]
  refine Eq.trans (sum_congr rfl fun S _ => ?_) (sum_walshProjection (𝕜 := ℂ) (X := Y))
  rw [mul_smul_comm, add_mul, smul_mul_assoc, one_mul, numberOperator_mul_walshProjection,
    ← add_smul, smul_smul, inv_mul_cancel₀ (add_natCast_ne_zero hlam #S), one_smul]

/-- **The resolvent is a left inverse of `λ + A`.** -/
theorem resolvent_mul_add_numberOperator {lam : ℂ} (hlam : 0 < lam.re) :
    resolvent ι Y lam * (lam • (1 : CubeFun ι Y →L[ℂ] CubeFun ι Y) + numberOperator ι Y) = 1 := by
  rw [resolvent, Finset.sum_mul]
  refine Eq.trans (sum_congr rfl fun S _ => ?_) (sum_walshProjection (𝕜 := ℂ) (X := Y))
  rw [smul_mul_assoc, mul_add, mul_smul_comm, mul_one, walshProjection_mul_numberOperator,
    ← add_smul, smul_smul, inv_mul_cancel₀ (add_natCast_ne_zero hlam #S), one_smul]

/-- On the open right half-plane `λ + A` is invertible. -/
theorem isUnit_add_numberOperator {lam : ℂ} (hlam : 0 < lam.re) :
    IsUnit (lam • (1 : CubeFun ι Y →L[ℂ] CubeFun ι Y) + numberOperator ι Y) :=
  ⟨⟨lam • 1 + numberOperator ι Y, resolvent ι Y lam, add_numberOperator_mul_resolvent hlam,
    resolvent_mul_add_numberOperator hlam⟩, rfl⟩

/-- On the open right half-plane the inverse of `λ + A` is the Walsh multiplier with symbol
`(λ + |S|)⁻¹`. -/
theorem inverse_add_numberOperator {lam : ℂ} (hlam : 0 < lam.re) :
    Ring.inverse (lam • (1 : CubeFun ι Y →L[ℂ] CubeFun ι Y) + numberOperator ι Y)
      = resolvent ι Y lam := by
  have hu : (⟨lam • 1 + numberOperator ι Y, resolvent ι Y lam,
      add_numberOperator_mul_resolvent hlam, resolvent_mul_add_numberOperator hlam⟩ :
      (CubeFun ι Y →L[ℂ] CubeFun ι Y)ˣ).val = lam • 1 + numberOperator ι Y := rfl
  rw [← hu, Ring.inverse_unit]
  rfl

/-- The resolvent multiplies the Walsh projection of `S` by `(λ + |S|)⁻¹`. -/
theorem resolvent_mul_walshProjection (lam : ℂ) (S : Finset ι) :
    resolvent ι Y lam * walshProjection ℂ Y S = (lam + #S)⁻¹ • walshProjection ℂ Y S := by
  rw [resolvent, Finset.sum_mul,
    Finset.sum_eq_single S (fun T _ hT => by
      rw [smul_mul_assoc, walshProjection_mul_of_ne hT, smul_zero])
      (fun h => absurd (mem_univ S) h),
    smul_mul_assoc, (walshProjection_idem S).eq]

/-! ### The block identity -/

/-- The block factor acts on the Walsh projection of `S` as the scalar
`1 - exp (-(λ + |S|) t)`. -/
theorem blockFactor_mul_walshProjection (lam : ℂ) (t : ℝ) (S : Finset ι) :
    (1 - Complex.exp (-lam * t) • noiseSemigroup ι Y (t : ℂ)) * walshProjection ℂ Y S
      = (1 - Complex.exp (-(lam + #S) * t)) • walshProjection ℂ Y S := by
  have he : -lam * (t : ℂ) + -(t : ℂ) * (#S : ℂ) = -(lam + (#S : ℂ)) * (t : ℂ) := by ring
  rw [sub_smul, one_smul, sub_mul, one_mul, smul_mul_assoc,
    noiseSemigroup_mul_walshProjection, smul_smul, ← Complex.exp_add, he]

/-- **The block identity, levelwise form.** For every complex `λ` in the open right half-plane and
every real `t`, the operator `(1 - exp (-λ t) • P t) * R λ` is the Walsh multiplier with symbol
`(1 - exp (-(λ + |S|) t)) / (λ + |S|)`. This is the purely algebraic content of the block identity;
no integration theory and no completeness of `Y` are used. -/
theorem blockIdentity_eq_sum (lam : ℂ) (t : ℝ) :
    (1 - Complex.exp (-lam * t) • noiseSemigroup ι Y (t : ℂ)) * resolvent ι Y lam
      = ∑ S : Finset ι,
          ((1 - Complex.exp (-(lam + #S) * t)) / (lam + #S)) • walshProjection ℂ Y S := by
  rw [resolvent, Finset.mul_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [mul_smul_comm, blockFactor_mul_walshProjection, smul_smul, div_eq_inv_mul]

/-- The integrand of the block identity is continuous, hence interval integrable. -/
private lemma intervalIntegrable_exp_smul (lam : ℂ) (S : Finset ι) (a b : ℝ) :
    IntervalIntegrable
      (fun u : ℝ => Complex.exp (-(lam + #S) * u) • walshProjection ℂ Y S)
      MeasureTheory.volume a b := by
  refine Continuous.intervalIntegrable ?_ a b
  have hc : Continuous fun u : ℝ => -(lam + (#S : ℂ)) * (u : ℂ) :=
    continuous_const.mul Complex.continuous_ofReal
  exact (Complex.continuous_exp.comp hc).smul continuous_const

section Integral

variable [CompleteSpace Y]

/-- The Bochner integral of the levelwise integrand. -/
private lemma integral_level (lam : ℂ) (hlam : 0 < lam.re) (S : Finset ι) (t : ℝ) :
    (∫ u in (0 : ℝ)..t, Complex.exp (-(lam + #S) * u) • walshProjection ℂ Y S)
      = ((1 - Complex.exp (-(lam + #S) * t)) / (lam + #S)) • walshProjection ℂ Y S := by
  have hne : -(lam + (#S : ℂ)) ≠ 0 := neg_ne_zero.2 (add_natCast_ne_zero hlam #S)
  rw [intervalIntegral.integral_smul_const, integral_exp_mul_complex hne]
  congr 1
  rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, div_neg, ← neg_div, neg_sub]

/-- **The block identity.** For every complex `λ` in the open right half-plane and every real `t`,
`(1 - exp (-λ t) • P t) * R λ = ∫ u in 0..t, exp (-λ u) • P u`, the integral being the Bochner
integral of a continuous operator-valued function on a compact interval. -/
theorem blockIdentity {lam : ℂ} (hlam : 0 < lam.re) (t : ℝ) :
    (1 - Complex.exp (-lam * t) • noiseSemigroup ι Y (t : ℂ)) * resolvent ι Y lam
      = ∫ u in (0 : ℝ)..t, Complex.exp (-lam * u) • noiseSemigroup ι Y (u : ℂ) := by
  have hint : ∀ u : ℝ, Complex.exp (-lam * u) • noiseSemigroup ι Y (u : ℂ)
      = ∑ S : Finset ι, Complex.exp (-(lam + #S) * u) • walshProjection ℂ Y S := by
    intro u
    rw [noiseSemigroup_eq_sum, smul_sum]
    refine sum_congr rfl fun S _ => ?_
    have he : -lam * (u : ℂ) + -(u : ℂ) * (#S : ℂ) = -(lam + (#S : ℂ)) * (u : ℂ) := by ring
    rw [smul_smul, ← Complex.exp_add, he]
  rw [blockIdentity_eq_sum lam t, intervalIntegral.integral_congr (g := fun u : ℝ =>
      ∑ S : Finset ι, Complex.exp (-(lam + #S) * u) • walshProjection ℂ Y S)
      (fun u _ => hint u),
    intervalIntegral.integral_finsetSum
      (fun S _ => intervalIntegrable_exp_smul lam S 0 t)]
  exact sum_congr rfl fun S _ => (integral_level lam hlam S t).symm

end Integral

/-- **The block integral is bounded by the length of the interval.** For `re λ ≥ 0` and `t ≥ 0`
the Bochner integral in the block identity has norm at most `t`; this is where contractivity of the
family on the nonnegative real axis enters. -/
theorem norm_blockIntegral_le {lam : ℂ} (hlam : 0 ≤ lam.re) {t : ℝ} (ht : 0 ≤ t) :
    ‖∫ u in (0 : ℝ)..t, Complex.exp (-lam * u) • noiseSemigroup ι Y (u : ℂ)‖ ≤ t := by
  have h : ∀ u ∈ Set.uIoc (0 : ℝ) t,
      ‖Complex.exp (-lam * u) • noiseSemigroup ι Y (u : ℂ)‖ ≤ 1 := by
    intro u hu
    rw [Set.uIoc_of_le ht] at hu
    have hu0 : (0 : ℝ) ≤ u := le_of_lt hu.1
    rw [norm_smul, Complex.norm_exp]
    have hre : (-lam * (u : ℂ)).re = -(lam.re * u) := by
      simp [Complex.mul_re]
    rw [hre]
    have h1 : Real.exp (-(lam.re * u)) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hlam hu0))
    have h2 : ‖noiseSemigroup ι Y (u : ℂ)‖ ≤ 1 := norm_noiseSemigroup_ofReal_le hu0
    calc Real.exp (-(lam.re * u)) * ‖noiseSemigroup ι Y (u : ℂ)‖
        ≤ 1 * 1 := by
          exact mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  refine (intervalIntegral.norm_integral_le_of_norm_le_const h).trans_eq ?_
  rw [sub_zero, abs_of_nonneg ht, one_mul]

end CosineNormGapAndPisier.NoiseComplexTime
