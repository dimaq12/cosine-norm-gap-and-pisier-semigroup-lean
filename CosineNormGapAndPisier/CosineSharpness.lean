/-
Copyright (c) 2026 Dmitry Serikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import CosineNormGapAndPisier.CosineFunction

/-!
# Diagonal cosine functions and the constant two

Let `𝕜` be `ℝ` or `ℂ`, let `ι` be an index set and `ω : ι → ℝ` a family of frequencies. We study
the diagonal cosine functions `C(t) = diag (cos (ω i t))`

* with values in the Banach algebra `ℓ^∞(ι)` (`linfty ω`), and
* with values in the bounded operators on `ℓ^p(ι)`, `1 ≤ p ≤ ∞` (`diagonal ω p`); for `p < ∞` this
  operator-valued function is strongly continuous.

Always `‖C(t) - 1‖ ≤ 2`, with equality whenever `ω i t = π` for some `i`. Consequently:

* for `ι = ℕ`, `ω n = n` one has `‖C(π / k) - 1‖ = 2` for every `k ≥ 1`, and
  `limsup_{t → 0+} ‖C(t) - 1‖ = 2`;
* for `ι = ℝ`, `ω x = x` one has `‖C(t) - 1‖ = 2` for every `t ≠ 0`.

Hence the hypothesis `‖C(t) - 1‖ ≤ 2` near `0` does not imply `C(t) → 1` in norm, even for strongly
continuous cosine functions on the Hilbert space `ℓ²(ℕ)`.
-/

open Filter Topology
open scoped ENNReal

namespace CosineNormGapAndPisier.CosineSharpness

open CosineFunction CosineFunction.CosineFunction

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*}

/-- The scalar `cos (a t)`, regarded as an element of `𝕜`. -/
noncomputable def coeff (𝕜 : Type*) [RCLike 𝕜] (a t : ℝ) : 𝕜 := ((Real.cos (a * t) : ℝ) : 𝕜)

/-- `|cos (a t)| ≤ 1`. -/
theorem norm_coeff_le (a t : ℝ) : ‖coeff 𝕜 a t‖ ≤ 1 := by
  rw [coeff, RCLike.norm_ofReal]; exact Real.abs_cos_le_one _

/-- `|cos (a t) - 1| ≤ 2`. -/
theorem norm_coeff_sub_one_le (a t : ℝ) : ‖coeff 𝕜 a t - 1‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one]; linarith [norm_coeff_le (𝕜 := 𝕜) a t]

/-- `|cos (a t) - 1| = 2` if `a t = π`. -/
theorem norm_coeff_sub_one_eq {a t : ℝ} (h : a * t = Real.pi) : ‖coeff 𝕜 a t - 1‖ = 2 := by
  rw [coeff, h, Real.cos_pi]
  have : ((-1 : ℝ) : 𝕜) - 1 = ((-2 : ℝ) : 𝕜) := by push_cast; ring
  rw [this, RCLike.norm_ofReal]; norm_num

/-- The scalar d'Alembert equation for `t ↦ cos (a t)`. -/
theorem coeff_add_add_coeff_sub (a t s : ℝ) :
    coeff 𝕜 a (t + s) + coeff 𝕜 a (t - s) = 2 * coeff 𝕜 a t * coeff 𝕜 a s := by
  simp only [coeff]
  rw [mul_add, mul_sub, Real.cos_add, Real.cos_sub]
  push_cast; ring

/-- The scalar function `t ↦ cos (a t)` is continuous. -/
theorem continuous_coeff (a : ℝ) : Continuous (coeff 𝕜 a) := by
  unfold coeff; fun_prop

/-! ### Values in the Banach algebra of bounded families -/

section LInfty

/-- The cosine function `t ↦ (cos (ω i t))ᵢ` with values in the Banach algebra `ℓ^∞(ι)`. -/
noncomputable def linfty (𝕜 : Type*) [RCLike 𝕜] (ω : ι → ℝ) :
    CosineFunction (lp (fun _ : ι => 𝕜) ∞) where
  toFun t := ⟨fun i => coeff 𝕜 (ω i) t, memℓp_infty ⟨1, by
    rintro _ ⟨i, rfl⟩; exact norm_coeff_le _ _⟩⟩
  zero' := by
    ext i
    simp [coeff]
  dalembert' t s := by
    rw [mul_assoc, two_mul]
    ext i
    have := coeff_add_add_coeff_sub (𝕜 := 𝕜) (ω i) t s
    simp only [lp.coeFn_add, lp.infty_coeFn_mul, Pi.add_apply, Pi.mul_apply]
    rw [this]; ring

/-- The coordinates of `linfty 𝕜 ω t`. -/
@[simp] theorem linfty_apply (ω : ι → ℝ) (t : ℝ) (i : ι) :
    (linfty 𝕜 ω t : ι → 𝕜) i = coeff 𝕜 (ω i) t := rfl

/-- `‖C(t) - 1‖ ≤ 2` for every diagonal cosine function in `ℓ^∞`. -/
theorem norm_linfty_sub_one_le (ω : ι → ℝ) (t : ℝ) : ‖linfty 𝕜 ω t - 1‖ ≤ 2 := by
  refine lp.norm_le_of_forall_le zero_le_two fun i => ?_
  rw [lp.coeFn_sub, Pi.sub_apply, linfty_apply, lp.infty_coeFn_one, Pi.one_apply]
  exact norm_coeff_sub_one_le _ _

/-- `‖C(t) - 1‖ = 2` in `ℓ^∞` as soon as `ω i t = π` for some index `i`. -/
theorem norm_linfty_sub_one_eq_two (ω : ι → ℝ) {t : ℝ} (i : ι) (h : ω i * t = Real.pi) :
    ‖linfty 𝕜 ω t - 1‖ = 2 := by
  refine le_antisymm (norm_linfty_sub_one_le ω t) ?_
  have h1 := lp.norm_apply_le_norm ENNReal.top_ne_zero (linfty 𝕜 ω t - 1) i
  rwa [lp.coeFn_sub, Pi.sub_apply, linfty_apply, lp.infty_coeFn_one, Pi.one_apply,
    norm_coeff_sub_one_eq h] at h1

end LInfty

/-! ### Operators on `ℓ^p` -/

section Diagonal

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
private theorem memℓp_coeff_mul (ω : ι → ℝ) (t : ℝ) (x : lp (fun _ : ι => 𝕜) p) :
    Memℓp (fun i => coeff 𝕜 (ω i) t * x i) p :=
  (lp.memℓp x).mono' fun i => by
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (norm_coeff_le _ _)

/-- The diagonal operator `x ↦ (cos (ω i t) xᵢ)ᵢ` on `ℓ^p(ι)`. -/
noncomputable def diagonalOp (𝕜 : Type*) [RCLike 𝕜] (ω : ι → ℝ) (t : ℝ) :
    lp (fun _ : ι => 𝕜) p →L[𝕜] lp (fun _ : ι => 𝕜) p :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun i => coeff 𝕜 (ω i) t * x i, memℓp_coeff_mul p ω t x⟩
      map_add' := fun x y => by ext i; exact mul_add _ _ _
      map_smul' := fun c x => by ext i; exact mul_left_comm _ _ _ } 1 fun x => by
    rw [one_mul]
    refine lp.norm_mono (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' fun i => ?_
    change ‖coeff 𝕜 (ω i) t * x i‖ ≤ ‖x i‖
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (norm_coeff_le _ _)

/-- The coordinates of the diagonal operator. -/
@[simp] theorem diagonalOp_apply (ω : ι → ℝ) (t : ℝ) (x : lp (fun _ : ι => 𝕜) p) (i : ι) :
    diagonalOp p 𝕜 ω t x i = coeff 𝕜 (ω i) t * x i := rfl

/-- The diagonal operators with entries `cos (ω i t)` are contractions. -/
theorem norm_diagonalOp_le (ω : ι → ℝ) (t : ℝ) : ‖diagonalOp p 𝕜 ω t‖ ≤ 1 := by
  unfold diagonalOp
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The diagonal cosine function `C(t) x = (cos (ω i t) xᵢ)ᵢ` with values in the algebra of bounded
operators on `ℓ^p(ι)`, `1 ≤ p ≤ ∞`. -/
noncomputable def diagonal (𝕜 : Type*) [RCLike 𝕜] (ω : ι → ℝ) :
    CosineFunction (lp (fun _ : ι => 𝕜) p →L[𝕜] lp (fun _ : ι => 𝕜) p) where
  toFun := diagonalOp p 𝕜 ω
  zero' := by
    ext x i
    change coeff 𝕜 (ω i) 0 * x i = x i
    simp [coeff]
  dalembert' t s := by
    rw [mul_assoc, two_mul]
    ext x i
    change coeff 𝕜 (ω i) (t + s) * x i + coeff 𝕜 (ω i) (t - s) * x i
      = coeff 𝕜 (ω i) t * (coeff 𝕜 (ω i) s * x i) + coeff 𝕜 (ω i) t * (coeff 𝕜 (ω i) s * x i)
    rw [← add_mul, coeff_add_add_coeff_sub]; ring

/-- The coordinates of the diagonal cosine function. -/
@[simp] theorem diagonal_apply (ω : ι → ℝ) (t : ℝ) (x : lp (fun _ : ι => 𝕜) p) (i : ι) :
    diagonal p 𝕜 ω t x i = coeff 𝕜 (ω i) t * x i := rfl

/-- `‖C(t) - 1‖ ≤ 2` for every diagonal cosine function on `ℓ^p`. -/
theorem norm_diagonal_sub_one_le (ω : ι → ℝ) (t : ℝ) : ‖diagonal p 𝕜 ω t - 1‖ ≤ 2 := by
  have h1 : ‖diagonal p 𝕜 ω t‖ ≤ 1 := norm_diagonalOp_le p ω t
  have h2 : ‖(1 : lp (fun _ : ι => 𝕜) p →L[𝕜] lp (fun _ : ι => 𝕜) p)‖ ≤ 1 :=
    ContinuousLinearMap.norm_id_le
  linarith [norm_sub_le (diagonal p 𝕜 ω t) 1]

/-- `‖C(t) - 1‖ = 2` on `ℓ^p` as soon as `ω i t = π` for some index `i`. -/
theorem norm_diagonal_sub_one_eq_two (ω : ι → ℝ) {t : ℝ} (i : ι) (h : ω i * t = Real.pi) :
    ‖diagonal p 𝕜 ω t - 1‖ = 2 := by
  classical
  have hp : 0 < p := zero_lt_one.trans_le Fact.out
  refine le_antisymm (norm_diagonal_sub_one_le p ω t) ?_
  set e : lp (fun _ : ι => 𝕜) p := lp.single p i (1 : 𝕜) with he
  have h1 : ‖e‖ = 1 := by rw [he, lp.norm_single hp, norm_one]
  have h2 := (diagonal p 𝕜 ω t - 1).le_opNorm e
  have h3 := lp.norm_apply_le_norm hp.ne' ((diagonal p 𝕜 ω t - 1) e) i
  have h4 : (diagonal p 𝕜 ω t - 1) e i = coeff 𝕜 (ω i) t - 1 := by
    change coeff 𝕜 (ω i) t * e i - e i = _
    rw [he, lp.single_apply_self, mul_one]
  rw [h4, norm_coeff_sub_one_eq h] at h3
  rw [h1, mul_one] at h2
  exact h3.trans h2

/-- **Strong continuity.** For `1 ≤ p < ∞` and arbitrary frequencies, `t ↦ C(t) x` is continuous on
the real line for every `x ∈ ℓ^p(ι)`. -/
theorem continuous_diagonal_apply (hp : p ≠ ∞) (ω : ι → ℝ) (x : lp (fun _ : ι => 𝕜) p) :
    Continuous fun t => diagonal p 𝕜 ω t x := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  rw [continuous_iff_continuousAt]
  intro s
  have hc : Continuous fun t => ‖diagonal p 𝕜 ω t x - diagonal p 𝕜 ω s x‖ := by
    simp only [lp.norm_eq_tsum_rpow hp0]
    refine Continuous.rpow_const ?_ fun _ => Or.inr (by positivity)
    refine continuous_tsum (u := fun i => 2 ^ p.toReal * ‖x i‖ ^ p.toReal) (fun i => ?_)
      (((lp.memℓp x).summable hp0).mul_left _) fun i t => ?_
    · refine Continuous.rpow_const ?_ fun _ => Or.inr hp0.le
      change Continuous fun t => ‖coeff 𝕜 (ω i) t * x i - coeff 𝕜 (ω i) s * x i‖
      have := continuous_coeff (𝕜 := 𝕜) (ω i)
      fun_prop
    · change ‖‖coeff 𝕜 (ω i) t * x i - coeff 𝕜 (ω i) s * x i‖ ^ p.toReal‖ ≤ _
      rw [Real.norm_of_nonneg (by positivity), ← Real.mul_rpow zero_le_two (norm_nonneg _),
        ← sub_mul, norm_mul]
      gcongr
      refine (norm_sub_le _ _).trans ?_
      linarith [norm_coeff_le (𝕜 := 𝕜) (ω i) t, norm_coeff_le (𝕜 := 𝕜) (ω i) s]
  have h0 := hc.tendsto s
  rw [sub_self, norm_zero] at h0
  exact tendsto_iff_norm_sub_tendsto_zero.2 h0

end Diagonal

/-! ### Failure of a law with the constant two -/

section Failure

/-- If `‖C(t) - 1‖ ≤ 2` for all `t` and `‖C(π / k) - 1‖ = 2` for all `k ≥ 1`, then
`limsup_{t → 0+} ‖C(t) - 1‖ = 2`. -/
theorem limsup_eq_two {A : Type*} [SeminormedRing A] (C : CosineFunction A)
    (hle : ∀ t, ‖C t - 1‖ ≤ 2) (heq : ∀ k : ℕ, 1 ≤ k → ‖C (Real.pi / k) - 1‖ = 2) :
    limsup (fun t => ‖C t - 1‖ₑ) (𝓝[>] (0 : ℝ)) = 2 := by
  refine le_antisymm (limsup_le_of_le (h := Eventually.of_forall fun t => ?_)) ?_
  · rw [← ofReal_norm]
    simpa using ENNReal.ofReal_le_ofReal (hle t)
  · refine le_limsup_of_frequently_le ?_
    have ht : Tendsto (fun k : ℕ => Real.pi / ((k + 1 : ℕ) : ℝ)) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => ?_⟩
      · exact (tendsto_const_div_atTop_nhds_zero_nat Real.pi).comp (tendsto_add_atTop_nat 1)
      · exact div_pos Real.pi_pos (Nat.cast_pos.2 k.succ_pos)
    refine ht.frequently (Eventually.frequently (Eventually.of_forall fun k => ?_))
    rw [← ofReal_norm, heq (k + 1) (by omega)]
    simp

/-- A cosine function in a real normed algebra whose upper limit at `0` equals `2` does not converge
to `1` in norm. -/
theorem not_tendsto_of_limsup_eq_two {A : Type*} [SeminormedRing A] [NormedAlgebra ℝ A]
    (C : CosineFunction A) (h : limsup (fun t => ‖C t - 1‖ₑ) (𝓝[>] (0 : ℝ)) = 2) :
    ¬ Tendsto C (𝓝 0) (𝓝 1) := by
  rw [← C.limsup_lt_three_halves_iff, h, not_lt]
  refine ENNReal.div_le_of_le_mul ?_
  norm_num

/-- For the frequencies `0, 1, 2, …`: `‖C(π / k) - 1‖ = 2` in `ℓ^∞(ℕ)` for every `k ≥ 1`. -/
theorem norm_linfty_nat_pi_div (k : ℕ) (hk : 1 ≤ k) :
    ‖linfty 𝕜 (fun n : ℕ => (n : ℝ)) (Real.pi / k) - 1‖ = 2 :=
  norm_linfty_sub_one_eq_two _ k (mul_div_cancel₀ _ (by
    have : k ≠ 0 := by omega
    exact_mod_cast this))

/-- For the frequencies `0, 1, 2, …`: `limsup_{t → 0+} ‖C(t) - 1‖ = 2` in `ℓ^∞(ℕ)`. -/
theorem limsup_linfty_nat :
    limsup (fun t => ‖linfty 𝕜 (fun n : ℕ => (n : ℝ)) t - 1‖ₑ) (𝓝[>] (0 : ℝ)) = 2 :=
  limsup_eq_two _ (norm_linfty_sub_one_le _) norm_linfty_nat_pi_div

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- For the frequencies `0, 1, 2, …`: `‖C(π / k) - 1‖ = 2` on `ℓ^p(ℕ)` for every `k ≥ 1`. -/
theorem norm_diagonal_nat_pi_div (k : ℕ) (hk : 1 ≤ k) :
    ‖diagonal p 𝕜 (fun n : ℕ => (n : ℝ)) (Real.pi / k) - 1‖ = 2 :=
  norm_diagonal_sub_one_eq_two p _ k (mul_div_cancel₀ _ (by
    have : k ≠ 0 := by omega
    exact_mod_cast this))

/-- For the frequencies `0, 1, 2, …`: `limsup_{t → 0+} ‖C(t) - 1‖ = 2` on `ℓ^p(ℕ)`. -/
theorem limsup_diagonal_nat :
    limsup (fun t => ‖diagonal p 𝕜 (fun n : ℕ => (n : ℝ)) t - 1‖ₑ) (𝓝[>] (0 : ℝ)) = 2 :=
  limsup_eq_two _ (norm_diagonal_sub_one_le p _) (norm_diagonal_nat_pi_div p)

/-- With every real number as a frequency, `‖C(t) - 1‖ = 2` on `ℓ^p(ℝ)` for every `t ≠ 0`. For
`p < ∞` this cosine function is strongly continuous by `continuous_diagonal_apply`. -/
theorem norm_diagonal_real_eq_two {t : ℝ} (ht : t ≠ 0) :
    ‖diagonal p 𝕜 (fun x : ℝ => x) t - 1‖ = 2 :=
  norm_diagonal_sub_one_eq_two p _ (Real.pi / t) (div_mul_cancel₀ _ ht)

/-- **A zero-two law cannot include the value two.** On the Hilbert space `ℓ²(ℕ)`, real or complex,
there is a strongly continuous cosine function with `‖C(t) - 1‖ ≤ 2` for all `t` which does not
converge to the identity in norm as `t → 0`. -/
theorem exists_stronglyContinuous_not_tendsto (𝕜 : Type*) [RCLike 𝕜] :
    ∃ C : CosineFunction (lp (fun _ : ℕ => 𝕜) 2 →L[𝕜] lp (fun _ : ℕ => 𝕜) 2),
      (∀ x, Continuous fun t => C t x) ∧ (∀ t, ‖C t - 1‖ ≤ 2) ∧
        (∀ k : ℕ, 1 ≤ k → ‖C (Real.pi / k) - 1‖ = 2) ∧ ¬ Tendsto C (𝓝 0) (𝓝 1) := by
  let _ : NormedAlgebra ℝ (lp (fun _ : ℕ => 𝕜) 2 →L[𝕜] lp (fun _ : ℕ => 𝕜) 2) :=
    NormedAlgebra.restrictScalars ℝ 𝕜 _
  exact ⟨diagonal 2 𝕜 fun n : ℕ => (n : ℝ), continuous_diagonal_apply 2 (by norm_num) _,
    norm_diagonal_sub_one_le 2 _, norm_diagonal_nat_pi_div 2,
    not_tendsto_of_limsup_eq_two _ (limsup_diagonal_nat 2)⟩

/-- The same failure in the Banach algebra `ℓ^∞(ℕ)`, real or complex. -/
theorem not_tendsto_linfty_nat (𝕜 : Type*) [RCLike 𝕜] :
    ¬ Tendsto (linfty 𝕜 fun n : ℕ => (n : ℝ)) (𝓝 0) (𝓝 1) := by
  let _ : NormedAlgebra ℝ (lp (fun _ : ℕ => 𝕜) ∞) := NormedAlgebra.restrictScalars ℝ 𝕜 _
  exact not_tendsto_of_limsup_eq_two _ limsup_linfty_nat

end Failure

end CosineNormGapAndPisier.CosineSharpness
