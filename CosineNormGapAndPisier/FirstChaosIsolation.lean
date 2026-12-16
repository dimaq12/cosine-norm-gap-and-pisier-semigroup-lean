/-
Copyright (c) 2026 Dmitry Serikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CosineNormGapAndPisier.NoiseComplexTime

/-!
# Isolating the first Walsh level by a root-of-unity average

Let `P z = noiseSemigroup (Fin m) Y z` be the noise operator at complex time `z`, so that `P z`
multiplies the Walsh projection of `S` by `exp (-z |S|)`. Fix `a > 0` and sample `P` at the `N`
points `a - i θ_j`, `θ_j = 2 π j / N`. Because the number operator has spectrum
`{0, 1, …, m} ⊆ ℕ`, the twisted average

`(exp a / N) ∑ j, exp (-i θ_j) • P (a - i θ_j)`

acts on the Walsh projection of `S` as `exp (a (1 - |S|)) / N` times `∑ j, ζ^{j(|S| - 1)}`, which
vanishes unless `N` divides `|S| - 1`. For `N ≥ 2` and `m ≤ N` the only level with `N ∣ |S| - 1`
and `|S| ≤ m` is `|S| = 1`, so the average is exactly the first-order projection
`rademacherProjection`. The two hypotheses are both needed: `N ≥ 2` rules out `|S| = 0` (for `N = 1`
the average equals `exp a • P a`, which is not `Rad₁` for any `m` — at `m = 0`, `Rad₁ = 0` whereas
`exp a • P a = exp a • 1`, which is why `N = m + 1` fails there), and
`m ≤ N` rules out `2 ≤ |S| ≤ m`.

The sample points are indexed by an arbitrary family of integer representatives `c j ≡ j (mod N)`;
the operators `P z` are `2 π i`-periodic, so the identity does not depend on the choice, while the
norm bound does, since only representatives with `|θ_j| ≤ π` lie in the sector supplied by the
sector bound. The symmetric representatives `c j = j` for `2 j < N` and `c j = j - N` otherwise are
the ones used in `norm_rademacherProjection_le_of_sectorBound`.

Main results:
* `rademacherProjection_eq_sampleAverage`, `rademacherProjection_eq_rootOfUnityAverage`: the
  isolation identity;
* `norm_rademacherProjection_le_of_sampleBound`: the bound `‖Rad₁‖ ≤ exp a · M` from a bound `M`
  on the norms of the sampled operators, carried here as a hypothesis;
* `norm_rademacherProjection_le_of_sectorBound`: the same bound with `a = π / tan φ₀` from a bound
  on `‖P z‖ `on the closed sector `|Im z| ≤ tan φ₀ · Re z`, again carried as a hypothesis.

No completeness of `Y` and no integration theory are used anywhere in this module.
-/

set_option maxSynthPendingDepth 3

open Finset

namespace CosineNormGapAndPisier.FirstChaosIsolation

open WalshPoissonSemigroup NoiseComplexTime

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-! ### Sample points -/

/-- The sample angle `2 π j / N`. -/
noncomputable def sampleAngle (N : ℕ) (j : ℤ) : ℝ := 2 * Real.pi * (j : ℝ) / (N : ℝ)

/-- The sample point `a - i · 2 π j / N`. -/
noncomputable def samplePoint (a : ℝ) (N : ℕ) (j : ℤ) : ℂ :=
  (a : ℂ) - (sampleAngle N j : ℂ) * Complex.I

@[simp] theorem samplePoint_re (a : ℝ) (N : ℕ) (j : ℤ) : (samplePoint a N j).re = a := by
  simp [samplePoint]

@[simp] theorem samplePoint_im (a : ℝ) (N : ℕ) (j : ℤ) :
    (samplePoint a N j).im = -sampleAngle N j := by
  simp [samplePoint]

/-! ### The twisted orthogonality relation for roots of unity -/

/-- `exp (2 π i p / N)` is an `N`-th root of unity. -/
private lemma rootOfUnity_pow {N : ℕ} (hN : 0 < N) (p : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (p : ℂ) / (N : ℂ)) ^ N = 1 := by
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  rw [← Complex.exp_nat_mul]
  have h : (N : ℂ) * (2 * Real.pi * Complex.I * (p : ℂ) / (N : ℂ))
      = (p : ℂ) * (2 * Real.pi * Complex.I) := by field_simp
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I p

/-- `exp (2 π i p / N) = 1` exactly when `N` divides `p`. -/
private lemma rootOfUnity_eq_one_iff {N : ℕ} (hN : 0 < N) (p : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (p : ℂ) / (N : ℂ)) = 1 ↔ (N : ℤ) ∣ p := by
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have h2 : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
    exact_mod_cast Real.pi_ne_zero
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    rw [div_eq_iff hNC] at hk
    have h : (2 * (Real.pi : ℂ) * Complex.I) * (p : ℂ)
        = (2 * (Real.pi : ℂ) * Complex.I) * ((N : ℂ) * (k : ℂ)) := by rw [hk]; ring
    have hpk : (p : ℂ) = (N : ℂ) * (k : ℂ) := mul_left_cancel₀ h2 h
    exact ⟨k, by exact_mod_cast hpk⟩
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    push_cast
    field_simp

/-- **Twisted orthogonality.** The `N` sample characters sum to `N` when `N` divides `p` and to
zero otherwise. -/
private lemma sum_rootOfUnity_pow {N : ℕ} (hN : 0 < N) (p : ℤ) :
    ∑ j : Fin N, Complex.exp (2 * Real.pi * Complex.I * (p : ℂ) / (N : ℂ)) ^ (j : ℕ)
      = if (N : ℤ) ∣ p then (N : ℂ) else 0 := by
  by_cases h : (N : ℤ) ∣ p
  · rw [ite_eq_left h, (rootOfUnity_eq_one_iff hN p).2 h]
    simp
  · rw [ite_eq_right h]
    have hne : Complex.exp (2 * Real.pi * Complex.I * (p : ℂ) / (N : ℂ)) ≠ 1 := fun hc =>
      h ((rootOfUnity_eq_one_iff hN p).1 hc)
    rw [Fin.sum_univ_eq_sum_range
      (fun j => Complex.exp (2 * Real.pi * Complex.I * (p : ℂ) / (N : ℂ)) ^ j) N,
      geom_sum_eq hne, rootOfUnity_pow hN p, sub_self, zero_div]

/-- For `2 ≤ N`, `m ≤ N` and `n ≤ m`, the integer `n - 1` is divisible by `N` only if `n = 1`. -/
private lemma not_dvd_sub_one {N m n : ℕ} (hN : 2 ≤ N) (hmN : m ≤ N) (hnm : n ≤ m)
    (hn : n ≠ 1) : ¬ ((N : ℤ) ∣ ((n : ℤ) - 1)) := by
  intro hdvd
  have habs : |(n : ℤ) - 1| < (N : ℤ) := by rw [abs_lt]; omega
  have := Int.eq_zero_of_abs_lt_dvd hdvd habs
  omega

/-! ### The isolation identity -/

/-- **Discrete isolation of the first Walsh level.** For `2 ≤ N`, `m ≤ N`, any real `a` and any
family of integer representatives `c j ≡ j (mod N)`, the first-order projection is the twisted
root-of-unity average of the noise operators at the sample points `a - i · 2 π (c j) / N`. -/
theorem rademacherProjection_eq_sampleAverage (m : ℕ) {N : ℕ} (hN : 2 ≤ N) (hmN : m ≤ N) (a : ℝ)
    (c : Fin N → ℤ) (hc : ∀ j : Fin N, (N : ℤ) ∣ (c j - ((j : ℕ) : ℤ))) :
    rademacherProjection ℂ (Fin m) Y
      = (((Real.exp a : ℝ) : ℂ) / (N : ℂ)) • ∑ j : Fin N,
          Complex.exp (-(sampleAngle N (c j) : ℂ) * Complex.I) •
            noiseSemigroup (Fin m) Y (samplePoint a N (c j)) := by
  have hN0 : 0 < N := lt_of_lt_of_le two_pos hN
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN0.ne'
  have hcancel : ∀ x y : ℂ, x / (N : ℂ) * (y * (N : ℂ)) = x * y := by
    intro x y; field_simp
  -- the coefficient of the Walsh projection of `S` in the average
  have hcoef : ∀ S : Finset (Fin m),
      ((Real.exp a : ℝ) : ℂ) / (N : ℂ) * ∑ j : Fin N,
          Complex.exp (-(sampleAngle N (c j) : ℂ) * Complex.I)
            * Complex.exp (-samplePoint a N (c j) * (#S : ℂ))
        = if #S = 1 then 1 else 0 := by
    intro S
    have hSm : #S ≤ m := le_trans (card_le_univ S) (le_of_eq (Fintype.card_fin m))
    have hξ0 : Complex.exp (2 * Real.pi * Complex.I * (((#S : ℤ) - 1 : ℤ) : ℂ) / (N : ℂ)) ≠ 0 :=
      Complex.exp_ne_zero _
    -- each summand is `exp (-a |S|)` times a power of the sample character
    have hterm : ∀ j : Fin N,
        Complex.exp (-(sampleAngle N (c j) : ℂ) * Complex.I)
            * Complex.exp (-samplePoint a N (c j) * (#S : ℂ))
          = Complex.exp (-(a : ℂ) * (#S : ℂ))
              * Complex.exp (2 * Real.pi * Complex.I * (((#S : ℤ) - 1 : ℤ) : ℂ) / (N : ℂ))
                  ^ (c j) := by
      intro j
      rw [← Complex.exp_int_mul, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp only [sampleAngle, samplePoint]
      push_cast
      ring
    -- the exponent may be replaced by the residue of `j`
    have hzpow : ∀ j : Fin N,
        Complex.exp (2 * Real.pi * Complex.I * (((#S : ℤ) - 1 : ℤ) : ℂ) / (N : ℂ)) ^ (c j)
          = Complex.exp (2 * Real.pi * Complex.I * (((#S : ℤ) - 1 : ℤ) : ℂ) / (N : ℂ))
              ^ ((j : ℕ) : ℤ) := by
      intro j
      obtain ⟨k, hk⟩ := hc j
      have hcj : c j = ((j : ℕ) : ℤ) + (N : ℤ) * k := by omega
      have hpN : Complex.exp (2 * Real.pi * Complex.I * (((#S : ℤ) - 1 : ℤ) : ℂ) / (N : ℂ))
          ^ ((N : ℕ) : ℤ) = 1 := by
        rw [zpow_natCast]
        exact rootOfUnity_pow hN0 ((#S : ℤ) - 1)
      rw [hcj, zpow_add₀ hξ0, zpow_mul, hpN, one_zpow, mul_one]
    rw [sum_congr rfl fun j _ => (hterm j).trans (by rw [hzpow j]), ← Finset.mul_sum]
    simp only [zpow_natCast]
    rw [sum_rootOfUnity_pow hN0 ((#S : ℤ) - 1)]
    by_cases h1 : #S = 1
    · rw [ite_eq_left (by rw [h1]; simp), ite_eq_left h1, h1, Nat.cast_one, mul_one, hcancel,
        Complex.ofReal_exp, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    · rw [ite_eq_right (not_dvd_sub_one hN hmN hSm h1), ite_eq_right h1, mul_zero, mul_zero]
  -- the first-order projection as a Walsh multiplier
  have hrad : rademacherProjection ℂ (Fin m) Y
      = ∑ S : Finset (Fin m), (if #S = 1 then (1 : ℂ) else 0) • walshProjection ℂ Y S := by
    have hsub : ∑ S ∈ powersetCard 1 (univ : Finset (Fin m)),
        (if #S = 1 then (1 : ℂ) else 0) • walshProjection ℂ Y S
        = ∑ S : Finset (Fin m), (if #S = 1 then (1 : ℂ) else 0) • walshProjection ℂ Y S :=
      Finset.sum_subset (Finset.subset_univ _) fun S _ hS => by
        rw [ite_eq_right fun h => hS (mem_powersetCard_univ.2 h), zero_smul]
    rw [rademacherProjection, ← hsub]
    exact sum_congr rfl fun S hS => by
      rw [ite_eq_left (mem_powersetCard_univ.1 hS), one_smul]
  -- expand the average as a Walsh multiplier and compare
  have hexpand : ∀ j : Fin N,
      Complex.exp (-(sampleAngle N (c j) : ℂ) * Complex.I) •
          noiseSemigroup (Fin m) Y (samplePoint a N (c j))
        = ∑ S : Finset (Fin m), (Complex.exp (-(sampleAngle N (c j) : ℂ) * Complex.I)
            * Complex.exp (-samplePoint a N (c j) * (#S : ℂ))) • walshProjection ℂ Y S := by
    intro j
    rw [noiseSemigroup_eq_sum, smul_sum]
    exact sum_congr rfl fun S _ => smul_smul _ _ _
  rw [hrad, sum_congr rfl fun j _ => hexpand j, Finset.sum_comm, smul_sum]
  exact sum_congr rfl fun S _ => by rw [← Finset.sum_smul, smul_smul, hcoef S]

/-- **Discrete isolation of the first Walsh level, root-of-unity form.** The special case of
`rademacherProjection_eq_sampleAverage` with the representatives `c j = j`. -/
theorem rademacherProjection_eq_rootOfUnityAverage (m : ℕ) {N : ℕ} (hN : 2 ≤ N) (hmN : m ≤ N)
    (a : ℝ) :
    rademacherProjection ℂ (Fin m) Y
      = (((Real.exp a : ℝ) : ℂ) / (N : ℂ)) • ∑ j : Fin N,
          Complex.exp (-(sampleAngle N ((j : ℕ) : ℤ) : ℂ) * Complex.I) •
            noiseSemigroup (Fin m) Y (samplePoint a N ((j : ℕ) : ℤ)) :=
  rademacherProjection_eq_sampleAverage m hN hmN a (fun j => ((j : ℕ) : ℤ)) fun j => by simp

/-- **Isolation at the choice `N = max m 2`.** Valid for every `m`, including `m = 0`; the choice
`N = m + 1` of the informal argument fails at `m = 0`. -/
theorem rademacherProjection_eq_rootOfUnityAverage_max (m : ℕ) (a : ℝ) :
    rademacherProjection ℂ (Fin m) Y
      = (((Real.exp a : ℝ) : ℂ) / ((max m 2 : ℕ) : ℂ)) • ∑ j : Fin (max m 2),
          Complex.exp (-(sampleAngle (max m 2) ((j : ℕ) : ℤ) : ℂ) * Complex.I) •
            noiseSemigroup (Fin m) Y (samplePoint a (max m 2) ((j : ℕ) : ℤ)) :=
  rademacherProjection_eq_rootOfUnityAverage m (le_max_right _ _) (le_max_left _ _) a

/-! ### The resulting norm bound -/

/-- **The norm bound from a bound on the sampled operators.** If every sampled operator has norm at
most `M`, then `‖Rad₁‖ ≤ exp a · M`. The hypothesis on the sampled operators is carried here; it is
the conclusion of the holomorphic-extension step. -/
theorem norm_rademacherProjection_le_of_sampleBound (m : ℕ) {N : ℕ} (hN : 2 ≤ N) (hmN : m ≤ N)
    (a : ℝ) (c : Fin N → ℤ) (hc : ∀ j : Fin N, (N : ℤ) ∣ (c j - ((j : ℕ) : ℤ))) {M : ℝ}
    (hM : ∀ j : Fin N, ‖noiseSemigroup (Fin m) Y (samplePoint a N (c j))‖ ≤ M) :
    ‖rademacherProjection ℂ (Fin m) Y‖ ≤ Real.exp a * M := by
  have hN0 : 0 < N := lt_of_lt_of_le two_pos hN
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN0
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM ⟨0, hN0⟩)
  rw [rademacherProjection_eq_sampleAverage m hN hmN a c hc, norm_smul]
  have hnorm : ‖((Real.exp a : ℝ) : ℂ) / (N : ℂ)‖ = Real.exp a / (N : ℝ) := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos a),
      Complex.norm_natCast]
  have hsum : ‖∑ j : Fin N, Complex.exp (-(sampleAngle N (c j) : ℂ) * Complex.I) •
      noiseSemigroup (Fin m) Y (samplePoint a N (c j))‖ ≤ (N : ℝ) * M :=
    calc ‖∑ j : Fin N, Complex.exp (-(sampleAngle N (c j) : ℂ) * Complex.I) •
          noiseSemigroup (Fin m) Y (samplePoint a N (c j))‖
        ≤ ∑ _j : Fin N, M := by
          refine norm_sum_le_of_le _ fun j _ => ?_
          rw [norm_smul, Complex.norm_exp,
            show (-(sampleAngle N (c j) : ℂ) * Complex.I).re = 0 by simp, Real.exp_zero, one_mul]
          exact hM j
      _ = (N : ℝ) * M := by rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hnorm]
  calc Real.exp a / (N : ℝ) * ‖∑ j : Fin N,
        Complex.exp (-(sampleAngle N (c j) : ℂ) * Complex.I) •
          noiseSemigroup (Fin m) Y (samplePoint a N (c j))‖
      ≤ Real.exp a / (N : ℝ) * ((N : ℝ) * M) := by
        exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = Real.exp a * M := by field_simp

/-- **The norm bound from a sector bound.** If `‖P z‖ ≤ M` on the closed sector
`|Im z| ≤ tan φ₀ · Re z` of the open right half-plane, then
`‖Rad₁‖ ≤ exp (π / tan φ₀) · M`. The sector bound is carried here as a hypothesis; it is exactly
what the holomorphic-extension step supplies. The sample points are taken at the symmetric
representatives, so that all sample angles satisfy `|θ_j| ≤ π` and all sample points lie in the
closed sector. -/
theorem norm_rademacherProjection_le_of_sectorBound (m : ℕ) {φ₀ M : ℝ} (hφ : 0 < φ₀)
    (hφ' : φ₀ < Real.pi / 2)
    (hbound : ∀ z : ℂ, 0 < z.re → |z.im| ≤ Real.tan φ₀ * z.re →
      ‖noiseSemigroup (Fin m) Y z‖ ≤ M) :
    ‖rademacherProjection ℂ (Fin m) Y‖ ≤ Real.exp (Real.pi / Real.tan φ₀) * M := by
  set N : ℕ := max m 2 with hNdef
  have hN : 2 ≤ N := le_max_right _ _
  have hmN : m ≤ N := le_max_left _ _
  have hN0 : 0 < N := lt_of_lt_of_le two_pos hN
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN0
  have htan : 0 < Real.tan φ₀ := Real.tan_pos_of_pos_of_lt_pi_div_two hφ hφ'
  set a : ℝ := Real.pi / Real.tan φ₀ with hadef
  have ha0 : 0 < a := div_pos Real.pi_pos htan
  have hta : Real.tan φ₀ * a = Real.pi := by rw [hadef]; field_simp
  set c : Fin N → ℤ := fun j => if 2 * (j : ℕ) < N then ((j : ℕ) : ℤ) else ((j : ℕ) : ℤ) - (N : ℤ)
    with hcdef
  have hc : ∀ j : Fin N, (N : ℤ) ∣ (c j - ((j : ℕ) : ℤ)) := by
    intro j
    simp only [hcdef]
    split
    · simp
    · exact ⟨-1, by ring⟩
  refine norm_rademacherProjection_le_of_sampleBound m hN hmN a c hc fun j => ?_
  have hj : (j : ℕ) < N := j.isLt
  have hcabs : 2 * |c j| ≤ (N : ℤ) := by
    have key : |2 * c j| ≤ (N : ℤ) := by
      rw [abs_le]
      simp only [hcdef]
      constructor <;> split <;> omega
    rwa [abs_mul, abs_two] at key
  have hangle : |sampleAngle N (c j)| ≤ Real.pi := by
    have hcR : 2 * |(c j : ℝ)| ≤ (N : ℝ) := by exact_mod_cast hcabs
    rw [sampleAngle, abs_div, abs_of_pos hNR, div_le_iff₀ hNR, abs_mul, abs_mul, abs_two,
      abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos, abs_nonneg ((c j : ℝ))]
  refine hbound _ (by rw [samplePoint_re]; exact ha0) ?_
  rw [samplePoint_im, samplePoint_re, abs_neg, hta]
  exact hangle

end CosineNormGapAndPisier.FirstChaosIsolation
