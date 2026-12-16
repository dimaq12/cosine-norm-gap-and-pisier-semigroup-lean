/-
Copyright (c) 2026 Dmitry Serikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CosineNormGapAndPisier.WalshPoissonSemigroup

/-!
# Uniform boundedness of the first-order projection implies B-convexity

Let `X` be a normed space over `𝕜 = ℝ` or `ℂ` and let `rademacherProjection 𝕜 (Fin m) X` be the
projection of `X`-valued functions on `{1, -1}^m` onto the span of the first-order Walsh functions,
with respect to the quadratic norm. The space is called K-convex if these projections are bounded
uniformly in `m`.

It is proved that if the projection in dimension `m` has norm at most `K` and `12 * K ^ 2 < m`, then
`X` is B-convex with parameters `(2 ^ m, 1 / (2 * √(3 * m)))`. Hence K-convexity implies
B-convexity. The proof applies the projection to the function whose values are `2 ^ m` vectors of
the unit ball violating B-convexity, and uses the lower bound
`2 ^ m * √(m / 3) ≤ ∑ δ, |∑ i, δ i|`, obtained from the second and fourth moments.

Also proved: the projection in dimension `m` has norm at most `√m` for every `X`, and norm at least
`√(m / 3)` when `X` is the space of functions on `{1, -1}^m` with the sum norm.

Only the implication from K-convexity to B-convexity is treated in this file.
-/

open Finset

namespace CosineNormGapAndPisier.KConvexToBConvex

open BConvexAverage WalshPoissonSemigroup

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- `X` is K-convex with constant `K`: the first-order projections on `X`-valued functions on the
sign cubes `{1, -1}^m` have norm at most `K` for all `m`. -/
def IsKConvexWith (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] (K : ℝ) :
    Prop :=
  ∀ m : ℕ, ‖rademacherProjection 𝕜 (Fin m) X‖ ≤ K

/-- `X` is K-convex if it is K-convex with some constant. -/
def IsKConvex (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop :=
  ∃ K : ℝ, IsKConvexWith 𝕜 X K

/-! ### Moments of the sum of signs -/

private lemma sum_cube_succ {m : ℕ} (F : (Fin (m + 1) → ℤˣ) → ℝ) :
    ∑ δ, F δ = ∑ δ : Fin m → ℤˣ, (F (Fin.cons 1 δ) + F (Fin.cons (-1) δ)) := by
  rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (m + 1) => ℤˣ) F, Fintype.sum_prod_type,
    UnitsInt.univ, sum_pair (by decide), ← sum_add_distrib]
  rfl

/-- Second moment of the sum of `m` signs: `∑ δ, (∑ i, δ i) ^ 2 = 2 ^ m * m`. -/
theorem sum_signs_sq (m : ℕ) :
    ∑ δ : Fin m → ℤˣ, (∑ i, ((δ i : ℤ) : ℝ)) ^ 2 = 2 ^ m * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : ∀ s : ℝ, (1 + s) ^ 2 + (-1 + s) ^ 2 = 2 * s ^ 2 + 2 := fun s => by ring
    rw [sum_cube_succ]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Units.val_one, Units.val_neg,
      Int.cast_one, Int.cast_neg, e, sum_add_distrib, ← mul_sum, ih]
    simp
    ring

/-- Fourth moment of the sum of `m` signs: `∑ δ, (∑ i, δ i) ^ 4 = 2 ^ m * (3 * m ^ 2 - 2 * m)`. -/
theorem sum_signs_pow_four (m : ℕ) :
    ∑ δ : Fin m → ℤˣ, (∑ i, ((δ i : ℤ) : ℝ)) ^ 4 = 2 ^ m * (3 * m ^ 2 - 2 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : ∀ s : ℝ, (1 + s) ^ 4 + (-1 + s) ^ 4 = 2 * s ^ 4 + 12 * s ^ 2 + 2 := fun s => by ring
    rw [sum_cube_succ]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Units.val_one, Units.val_neg,
      Int.cast_one, Int.cast_neg, e, sum_add_distrib, ← mul_sum, ih, sum_signs_sq]
    simp
    ring

private lemma sqrt_div_three (m : ℕ) : √((m : ℝ) / 3) = √(3 * m) / 3 := by
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 * m by positivity)
  linarith

/-- **First absolute moment of the sum of signs**, lower bound:
`2 ^ m * √(m / 3) ≤ ∑ δ, |∑ i, δ i|`. -/
theorem le_sum_abs_signs (m : ℕ) :
    2 ^ m * √((m : ℝ) / 3) ≤ ∑ δ : Fin m → ℤˣ, |∑ i, ((δ i : ℤ) : ℝ)| := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [sqrt_div_three]
  set s := √(3 * (m : ℝ)) with hs
  have hspos : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs2 : s ^ 2 = 3 * m := Real.sq_sqrt (by positivity)
  have h1 : ∀ v : ℝ, 3 * s ^ 2 * v ^ 2 - v ^ 4 ≤ 2 * s ^ 3 * |v| := by
    intro v
    have h : 0 ≤ |v| * ((|v| - s) ^ 2 * (|v| + 2 * s)) := by positivity
    have h2 : |v| ^ 2 = v ^ 2 := sq_abs v
    have h4 : |v| ^ 4 = v ^ 4 := by rw [show 4 = 2 * 2 from rfl, pow_mul, h2, ← pow_mul]
    nlinarith
  have h2 := sum_le_sum fun (δ : Fin m → ℤˣ) (_ : δ ∈ univ) => h1 (∑ i, ((δ i : ℤ) : ℝ))
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_signs_sq, sum_signs_pow_four] at h2
  have h3 : 2 * s ^ 3 * (2 ^ m * (s / 3))
      ≤ 3 * s ^ 2 * (2 ^ m * m) - 2 ^ m * (3 * m ^ 2 - 2 * m) := by
    have e : 2 * s ^ 3 * (2 ^ m * (s / 3)) = 2 ^ m * (2 / 3 * (s ^ 2) ^ 2) := by ring
    rw [e, hs2]
    have : (0 : ℝ) < 2 ^ m * m := by positivity
    nlinarith
  exact le_of_mul_le_mul_left (h3.trans h2) (by positivity)

/-- First absolute moment of the sum of signs, upper bound: `∑ δ, |∑ i, δ i| ≤ 2 ^ m * √m`. -/
theorem sum_abs_signs_le (m : ℕ) :
    ∑ δ : Fin m → ℤˣ, |∑ i, ((δ i : ℤ) : ℝ)| ≤ 2 ^ m * √(m : ℝ) := by
  refine le_of_sq_le_sq ?_ (by positivity)
  have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin m → ℤˣ)))
    (f := fun δ => |∑ i, ((δ i : ℤ) : ℝ)|)
  simp only [sq_abs, sum_signs_sq] at h
  refine h.trans_eq ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
  simp
  ring

/-! ### Bounds for the first-order projection -/

/-- For every normed space `X` the first-order projection in dimension `m` has norm at most
`√m`. -/
theorem norm_rademacherProjection_le_sqrt (m : ℕ) :
    ‖rademacherProjection 𝕜 (Fin m) X‖ ≤ √(m : ℝ) := by
  have e : rademacherProjection 𝕜 (Fin m) X = ∑ δ : Fin m → ℤˣ,
      (((2 ^ m)⁻¹ * ∑ i, ((δ i : ℤ) : ℝ) : ℝ) : 𝕜) • translation 𝕜 X δ := by
    ext f ε
    rw [rademacherProjection_apply, smul_sum]
    have e1 : (∑ δ : Fin m → ℤˣ, (((2 ^ m)⁻¹ * ∑ i, ((δ i : ℤ) : ℝ) : ℝ) : 𝕜) •
        translation 𝕜 X δ) f ε = ∑ δ : Fin m → ℤˣ,
          (((2 ^ m)⁻¹ * ∑ i, ((δ i : ℤ) : ℝ) : ℝ) : 𝕜) • f (ε * δ) := by
      simp [_root_.sum_apply]
    rw [e1]
    refine ((Equiv.sum_comp (Equiv.mulLeft ε) _).symm).trans (sum_congr rfl fun δ _ => ?_)
    change (2 ^ Fintype.card (Fin m) : 𝕜)⁻¹ • (∑ i, ((ε i : ℤ) : 𝕜) * (((ε i * δ i : ℤˣ) : ℤ) : 𝕜)) •
      f (ε * δ) = _
    have e2 : ∀ i, ((ε i : ℤ) : 𝕜) * (((ε i * δ i : ℤˣ) : ℤ) : 𝕜) = ((δ i : ℤ) : 𝕜) := fun i => by
      rw [← Int.cast_mul, ← Units.val_mul, ← mul_assoc, Int.units_mul_self, one_mul]
    simp only [e2, smul_smul, Fintype.card_fin]
    push_cast
    rfl
  rw [e]
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  calc _ ≤ ∑ δ : Fin m → ℤˣ, (2 ^ m)⁻¹ * |∑ i, ((δ i : ℤ) : ℝ)| := by
        refine norm_sum_le_of_le _ fun δ _ => ?_
        rw [norm_smul, RCLike.norm_ofReal, abs_mul, abs_of_pos (inv_pos.2 h2)]
        exact mul_le_of_le_one_right (by positivity) (norm_translation_le δ)
    _ ≤ √(m : ℝ) := by
        rw [← mul_sum, inv_mul_le_iff₀ h2]
        exact sum_abs_signs_le m

/-- If all signed sums of the vectors `x δ` of the unit ball have norm at least
`(1 - η) * N`, `N` the number of vectors, then real combinations with coefficients bounded by `M`
are bounded below by the absolute sum of the coefficients, up to `η * N * M`. -/
theorem sum_abs_sub_le_norm_sum {Ω : Type*} [Fintype Ω] (x : Ω → X) (hx : ∀ δ, ‖x δ‖ ≤ 1) {η : ℝ}
    (hθ : ∀ θ : Ω → ℤˣ, (1 - η) * Fintype.card Ω ≤ ‖∑ δ, θ δ • x δ‖) (a : Ω → ℝ) {M : ℝ}
    (hM : 0 ≤ M) (ha : ∀ δ, |a δ| ≤ M) :
    ∑ δ, |a δ| - η * Fintype.card Ω * M ≤ ‖∑ δ, (a δ : 𝕜) • x δ‖ := by
  classical
  let θ : Ω → ℤˣ := fun δ => if 0 ≤ a δ then 1 else -1
  have h1 : ∀ δ, ‖((M * ((θ δ : ℤ) : ℝ) - a δ : ℝ) : 𝕜) • x δ‖ ≤ M - |a δ| := by
    intro δ
    rw [norm_smul, RCLike.norm_ofReal]
    have h0 : |M * ((θ δ : ℤ) : ℝ) - a δ| = M - |a δ| := by
      have hb := ha δ
      by_cases h : 0 ≤ a δ
      · rw [abs_of_nonneg h] at hb ⊢
        simp only [θ, h, ite_true, Units.val_one, Int.cast_one, mul_one]
        exact abs_of_nonneg (by linarith)
      · rw [abs_of_neg (not_le.1 h)] at hb ⊢
        simp only [θ, h, ite_false, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
          mul_neg, mul_one]
        rw [abs_of_nonpos (by linarith)]
        ring
    rw [h0]
    exact mul_le_of_le_one_right (by linarith [ha δ]) (hx δ)
  have h2 : (M : 𝕜) • ∑ δ, θ δ • x δ
      = ∑ δ, (a δ : 𝕜) • x δ + ∑ δ, ((M * ((θ δ : ℤ) : ℝ) - a δ : ℝ) : 𝕜) • x δ := by
    rw [smul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun δ _ => ?_
    rw [← add_smul, Units.smul_def, ← Int.cast_smul_eq_zsmul 𝕜, smul_smul]
    congr 1
    push_cast
    ring
  have h3 : M * ((1 - η) * Fintype.card Ω) ≤ ‖(M : 𝕜) • ∑ δ, θ δ • x δ‖ := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg hM]
    exact mul_le_mul_of_nonneg_left (hθ θ) hM
  have h4 : ‖∑ δ, ((M * ((θ δ : ℤ) : ℝ) - a δ : ℝ) : 𝕜) • x δ‖
      ≤ Fintype.card Ω * M - ∑ δ, |a δ| := by
    refine (norm_sum_le_of_le _ fun δ _ => h1 δ).trans_eq ?_
    simp [sum_sub_distrib]
  rw [h2] at h3
  have h5 := norm_add_le (∑ δ, (a δ : 𝕜) • x δ)
    (∑ δ, ((M * ((θ δ : ℤ) : ℝ) - a δ : ℝ) : 𝕜) • x δ)
  linarith

/-- **Lower bound for the first-order projection.** If `X` contains `2 ^ m` vectors of the unit ball
all of whose signed sums have norm at least `(1 - η) * 2 ^ m`, then the first-order projection in
dimension `m` has norm at least `√(m / 3) - η * m`. -/
theorem le_norm_rademacherProjection {m : ℕ} (x : (Fin m → ℤˣ) → X) (hx : ∀ δ, ‖x δ‖ ≤ 1) {η : ℝ}
    (hθ : ∀ θ : (Fin m → ℤˣ) → ℤˣ, (1 - η) * 2 ^ m ≤ ‖∑ δ, θ δ • x δ‖) :
    √((m : ℝ) / 3) - η * m ≤ ‖rademacherProjection 𝕜 (Fin m) X‖ := by
  set c := √((m : ℝ) / 3) - η * m with hc
  rcases le_or_gt c 0 with h0 | h0
  · exact h0.trans (norm_nonneg _)
  have hN : (Fintype.card (Fin m → ℤˣ) : ℝ) = 2 ^ m := by simp
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  let F : CubeFun (Fin m) X := WithLp.toLp 2 x
  have hpt : ∀ ε, c ≤ ‖rademacherProjection 𝕜 (Fin m) X F ε‖ := by
    intro ε
    have e1 : rademacherProjection 𝕜 (Fin m) X F ε = (((2 ^ m)⁻¹ : ℝ) : 𝕜) •
        ∑ δ : Fin m → ℤˣ, ((∑ i, (((ε * δ) i : ℤˣ) : ℤ) : ℝ) : 𝕜) • x δ := by
      rw [rademacherProjection_apply, Fintype.card_fin]
      simp only [Pi.mul_apply, Units.val_mul]
      push_cast
      rfl
    have h3 := sum_abs_sub_le_norm_sum (𝕜 := 𝕜) x hx (η := η) (by rwa [hN])
      (fun δ => ∑ i, ((((ε * δ) i : ℤˣ) : ℤ) : ℝ)) (M := m) (Nat.cast_nonneg m) fun δ => by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        have : ∀ u : ℤˣ, |((u : ℤ) : ℝ)| = 1 := fun u => by
          rcases Int.units_eq_one_or u with h | h <;> simp [h]
        simp [this]
    have h4 : ∑ δ : Fin m → ℤˣ, |∑ i, ((((ε * δ) i : ℤˣ) : ℤ) : ℝ)|
        = ∑ δ : Fin m → ℤˣ, |∑ i, ((δ i : ℤ) : ℝ)| :=
      Equiv.sum_comp (Equiv.mulLeft ε) fun δ : Fin m → ℤˣ => |∑ i, ((δ i : ℤ) : ℝ)|
    rw [h4, hN] at h3
    have h5 := le_sum_abs_signs m
    rw [e1, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 h2), le_inv_mul_iff₀ h2, hc]
    linarith
  have hF : ‖F‖ ^ 2 ≤ 2 ^ m := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ δ, ‖F δ‖ ^ 2 ≤ ∑ _δ : Fin m → ℤˣ, (1 : ℝ) :=
          sum_le_sum fun δ _ => pow_le_one₀ (norm_nonneg _) (hx δ)
      _ = 2 ^ m := by simp
  have hR : 2 ^ m * c ^ 2 ≤ ‖rademacherProjection 𝕜 (Fin m) X F‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc 2 ^ m * c ^ 2 = ∑ _δ : Fin m → ℤˣ, c ^ 2 := by rw [sum_const, card_univ, nsmul_eq_mul, hN]
      _ ≤ _ := sum_le_sum fun ε _ => pow_le_pow_left₀ h0.le (hpt ε) 2
  have hop : ‖rademacherProjection 𝕜 (Fin m) X F‖ ^ 2
      ≤ ‖rademacherProjection 𝕜 (Fin m) X‖ ^ 2 * 2 ^ m := by
    calc _ ≤ (‖rademacherProjection 𝕜 (Fin m) X‖ * ‖F‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm _ _) 2
      _ ≤ _ := by rw [mul_pow]; gcongr
  have hfin : c ^ 2 ≤ ‖rademacherProjection 𝕜 (Fin m) X‖ ^ 2 :=
    le_of_mul_le_mul_left ((hR.trans hop).trans_eq (mul_comm _ _)) h2
  exact (pow_le_pow_iff_left₀ h0.le (norm_nonneg _) two_ne_zero).1 hfin

/-- For the space of scalar functions on `{1, -1}^m` with the sum norm, the first-order projection
in dimension `m` has norm at least `√(m / 3)`. -/
theorem sqrt_le_norm_rademacherProjection_l1 (m : ℕ) : √((m : ℝ) / 3)
    ≤ ‖rademacherProjection 𝕜 (Fin m) (PiLp 1 fun _ : Fin m → ℤˣ => 𝕜)‖ := by
  classical
  have e : ∀ (θ : (Fin m → ℤˣ) → ℤˣ) (ω : Fin m → ℤˣ),
      (∑ δ, θ δ • (WithLp.toLp 1 (Pi.single δ (1 : 𝕜)) : PiLp 1 fun _ : Fin m → ℤˣ => 𝕜)) ω
        = θ ω • (1 : 𝕜) := by
    intro θ ω
    simp [Units.smul_def, Pi.single_apply]
  have h := le_norm_rademacherProjection (𝕜 := 𝕜) (m := m) (η := 0)
    (fun δ => (WithLp.toLp 1 (Pi.single δ (1 : 𝕜)) : PiLp 1 fun _ : Fin m → ℤˣ => 𝕜))
    (fun δ => by
      rw [PiLp.norm_eq_of_L1]
      simp [Pi.single_apply, apply_ite norm])
    (fun θ => by
      rw [PiLp.norm_eq_of_L1, sum_congr rfl fun ω _ => congrArg norm (e θ ω)]
      simp)
  simpa using h

/-! ### From K-convexity to B-convexity -/

/-- **A bounded first-order projection in one large dimension gives B-convexity.** If the
first-order projection on `X`-valued functions on `{1, -1}^m` has norm at most `K` and
`12 * K ^ 2 < m`, then `X` is B-convex with parameters `(2 ^ m, 1 / (2 * √(3 * m)))`. -/
theorem isBConvexWith_of_norm_rademacherProjection_le {m : ℕ} {K : ℝ}
    (hK : ‖rademacherProjection 𝕜 (Fin m) X‖ ≤ K) (hm : 12 * K ^ 2 < m) :
    IsBConvexWith X (2 ^ m) (1 / (2 * √(3 * m))) := by
  intro x hx
  by_contra hcon
  push Not at hcon
  have hm' : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hm
  let e : (Fin m → ℤˣ) ≃ Fin (2 ^ m) := Fintype.equivFinOfCardEq (by simp)
  have h := le_norm_rademacherProjection (𝕜 := 𝕜) (fun δ => x (e δ)) (fun δ => hx _)
    (η := 1 / (2 * √(3 * m))) fun θ => by
      have h1 := hcon fun i => θ (e.symm i)
      have h2 : ∑ δ, θ δ • x (e δ) = ∑ i, θ (e.symm i) • x i := by
        rw [← Equiv.sum_comp e]
        simp
      rw [h2]
      push_cast at h1
      exact h1.le
  rw [sqrt_div_three] at h
  have hspos : 0 < √(3 * (m : ℝ)) := Real.sqrt_pos.2 (by positivity)
  have hs2 : √(3 * (m : ℝ)) ^ 2 = 3 * m := Real.sq_sqrt (by positivity)
  set s := √(3 * (m : ℝ))
  have h3 : 1 / (2 * s) * m = s / 6 := by
    rw [show (m : ℝ) = s ^ 2 / 3 by linarith]
    field_simp
    norm_num
  rw [h3] at h
  have h4 : s / 6 ≤ K := by linarith
  have h5 : (s / 6) ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
  nlinarith

/-- **K-convexity implies B-convexity, with explicit parameters.** If `X` is K-convex with constant
`K`, then for every `m > 12 * K ^ 2` it is B-convex with parameters
`(2 ^ m, 1 / (2 * √(3 * m)))`. -/
theorem IsKConvexWith.isBConvexWith {K : ℝ} (h : IsKConvexWith 𝕜 X K) {m : ℕ}
    (hm : 12 * K ^ 2 < m) : IsBConvexWith X (2 ^ m) (1 / (2 * √(3 * m))) :=
  isBConvexWith_of_norm_rademacherProjection_le (h m) hm

/-- **K-convexity implies B-convexity.** -/
theorem IsKConvex.isBConvex (h : IsKConvex 𝕜 X) : IsBConvex X := by
  obtain ⟨K, hK⟩ := h
  obtain ⟨m, hm⟩ := exists_nat_gt (12 * K ^ 2)
  have hm' : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hm
  exact ⟨2 ^ m, by positivity, _, by positivity, hK.isBConvexWith hm⟩

end CosineNormGapAndPisier.KConvexToBConvex
