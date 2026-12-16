/-
Copyright (c) 2026 Dmitry Serikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CosineNormGapAndPisier.BConvexAverage

/-!
# Products of complements of commuting contractive idempotents

Let `Z` be a normed space over `ℝ` or `ℂ` which is B-convex with parameters `(k, η)`, `k ≥ 1`, and
let `P 0, …, P (k - 1)` be pairwise commuting idempotent operators on `Z` of norm at most one. The
triangle inequality gives `‖∏ i, (1 - P i)‖ ≤ 2 ^ k`. It is proved here that
`‖∏ i, (1 - P i)‖ ≤ 2 ^ k - η`.

As a consequence, if `T = ∑ a, c a • E a` is a convex combination of pairwise commuting contractive
idempotents, then `‖(1 - T) ^ k‖ ≤ 2 ^ k - η`.

Besides the versions for operators, versions are given for the image of a commutative ring under a
ring homomorphism into the operators; these avoid products over noncommutative rings.
Completeness of `Z` is not needed.
-/

open Finset

namespace CosineNormGapAndPisier.CommutingProjectionDefect

open BConvexAverage

universe v

variable {𝕜 : Type*} [RCLike 𝕜] {Z : Type v} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

private lemma prod_mul_idem {R ι : Type*} [CommRing R] [DecidableEq ι] {p : ι → R}
    (hp : ∀ i, IsIdempotentElem (p i)) (B : Finset ι) (i : ι) :
    (∏ j ∈ B, p j) * p i = ∏ j ∈ insert i B, p j := by
  by_cases hi : i ∈ B
  · rw [insert_eq_of_mem hi, ← mul_prod_erase B p hi, mul_right_comm, (hp i).eq]
  · rw [prod_insert hi, mul_comm]

/-- The image of a product in a commutative ring under a ring homomorphism into a possibly
noncommutative ring is the product of the commuting images. -/
theorem map_prod_eq_noncommProd {R S ι : Type*} [CommRing R] [Ring S] (φ : R →+* S) (s : Finset ι)
    {f : ι → R} {g : ι → S} (h : ∀ i, φ (f i) = g i)
    (comm : (s : Set ι).Pairwise (Function.onFun Commute g)) :
    φ (∏ i ∈ s, f i) = s.noncommProd g comm := by
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons a s ha ih => rw [prod_cons, map_mul, noncommProd_cons, h, ih]

/-- The image of a product of elements with contractive images is contractive. -/
theorem norm_map_prod_le_one {R ι : Type*} [CommRing R] (φ : R →+* (Z →L[𝕜] Z)) {p : ι → R}
    (h1 : ∀ i, ‖φ (p i)‖ ≤ 1) (B : Finset ι) : ‖φ (∏ i ∈ B, p i)‖ ≤ 1 := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    rw [prod_empty, map_one]
    exact ContinuousLinearMap.norm_id_le
  | insert a s ha ih =>
    rw [prod_insert ha, map_mul]
    exact (norm_mul_le _ _).trans
      ((mul_le_mul (h1 a) ih (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))

private lemma norm_map_prod_apply_le {R : Type*} [CommRing R] (φ : R →+* (Z →L[𝕜] Z)) {k : ℕ}
    (hk : 0 < k) {η : ℝ} (hB : IsBConvexWith Z k η) {p : Fin k → R}
    (hp : ∀ i, IsIdempotentElem (p i)) (h1 : ∀ i, ‖φ (p i)‖ ≤ 1) (x : Z) (hx : ‖x‖ ≤ 1) :
    ‖φ (∏ i, (1 - p i)) x‖ ≤ 2 ^ k - η := by
  classical
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨g, hg1, hg⟩ := exists_dual_vector'' 𝕜 (φ (∏ i, (1 - p i)) x)
  -- the signed real parts occurring in the expansion over subsets
  let a : Finset (Fin k) → ℝ := fun A => (-1) ^ #A * RCLike.re (g (φ (∏ i ∈ A, p i) x))
  have hgle : ∀ (y : Z), ‖g y‖ ≤ ‖y‖ := fun y =>
    (g.le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg _) hg1)
  have hEle : ∀ (A : Finset (Fin k)) (y : Z), ‖φ (∏ i ∈ A, p i) y‖ ≤ ‖y‖ := fun A y =>
    ((φ (∏ i ∈ A, p i)).le_opNorm y).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_map_prod_le_one φ h1 A))
  have ha1 : ∀ A, a A ≤ 1 := by
    intro A
    calc a A ≤ |a A| := le_abs_self _
      _ = |RCLike.re (g (φ (∏ i ∈ A, p i) x))| := by simp [a, abs_mul]
      _ ≤ ‖g (φ (∏ i ∈ A, p i) x)‖ := RCLike.abs_re_le_norm _
      _ ≤ 1 := (hgle _).trans ((hEle A x).trans hx)
  have hsum : ‖φ (∏ i, (1 - p i)) x‖ = ∑ A, a A := by
    have e : ∏ i, (1 - p i) = ∑ A : Finset (Fin k), (-1) ^ #A * ∏ i ∈ A, p i := by
      simp_rw [sub_eq_add_neg, prod_one_add, powerset_univ]
      exact sum_congr rfl fun A _ => by simp [prod_neg]
    have e2 : g (φ (∏ i, (1 - p i)) x)
        = ∑ A : Finset (Fin k), (-1) ^ #A * g (φ (∏ i ∈ A, p i) x) := by
      rw [e, map_sum, _root_.sum_apply, map_sum]
      refine sum_congr rfl fun A _ => ?_
      rcases Nat.even_or_odd #A with h | h
      · simp [h.neg_one_pow]
      · simp [h.neg_one_pow]
    have e3 := congrArg RCLike.re (hg.symm.trans e2)
    rw [RCLike.ofReal_re, map_sum] at e3
    rw [e3]
    refine sum_congr rfl fun A _ => ?_
    have : ((-1 : 𝕜) ^ #A) = (((-1 : ℝ) ^ #A : ℝ) : 𝕜) := by push_cast; rfl
    rw [this, RCLike.re_ofReal_mul]
  -- B-convexity applied to the vectors `P i x`
  obtain ⟨θ, hθ⟩ := hB (fun i => φ (p i) x) fun i =>
    ((φ (p i)).le_opNorm x).trans ((mul_le_mul (h1 i) hx (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  let B : Finset (Fin k) := univ.filter fun i => θ i = 1
  have hins : ∀ i, a (insert i B)
      = (-1) ^ #B * RCLike.re (g (φ (∏ j ∈ B, p j) (θ i • φ (p i) x))) := by
    intro i
    have e : φ (∏ j ∈ insert i B, p j) x = φ (∏ j ∈ B, p j) (φ (p i) x) := by
      rw [← prod_mul_idem hp, map_mul]; rfl
    simp only [a, e]
    rcases Int.units_eq_one_or (θ i) with h | h
    · have : i ∈ B := by simp [B, h]
      rw [insert_eq_of_mem this, h, one_smul]
    · have : i ∉ B := by simp [B, h]
      rw [card_insert_of_notMem this, h, Units.neg_smul, one_smul, map_neg, map_neg, map_neg,
        pow_succ]
      ring
  have hsB : ∑ i, a (insert i B) ≤ (1 - η) * k := by
    simp_rw [hins]
    rw [← mul_sum, ← map_sum, ← map_sum, ← map_sum]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact (RCLike.abs_re_le_norm _).trans ((hgle _).trans ((hEle B _).trans hθ))
  obtain ⟨i, hi⟩ : ∃ i, a (insert i B) ≤ 1 - η := by
    by_contra hcon
    push Not at hcon
    have : ∑ _i : Fin k, (1 - η) < ∑ i, a (insert i B) :=
      sum_lt_sum_of_nonempty ⟨⟨0, hk⟩, mem_univ _⟩ fun _ _ => hcon _
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith
  rw [hsum, ← add_sum_erase _ a (mem_univ (insert i B))]
  have hrest : ∑ A ∈ univ.erase (insert i B), a A ≤ 2 ^ k - 1 := by
    calc ∑ A ∈ univ.erase (insert i B), a A ≤ ∑ _A ∈ univ.erase (insert i B), (1 : ℝ) :=
          sum_le_sum fun A _ => ha1 A
      _ = 2 ^ k - 1 := by
          rw [sum_erase_eq_sub (mem_univ _)]
          simp
  linarith

/-- **Defect for commuting contractive idempotents, commutative form.** Let `φ` be a ring
homomorphism from a commutative ring to the operators on a space `Z` that is B-convex with
parameters `(k, η)`, `k ≥ 1`. If `p i` are idempotents with `‖φ (p i)‖ ≤ 1`, then the image of
`∏ i, (1 - p i)` has norm at most `2 ^ k - η`. -/
theorem norm_map_prod_one_sub_le {R : Type*} [CommRing R] (φ : R →+* (Z →L[𝕜] Z)) {k : ℕ}
    (hk : 0 < k) {η : ℝ} (hB : IsBConvexWith Z k η) {p : Fin k → R}
    (hp : ∀ i, IsIdempotentElem (p i)) (h1 : ∀ i, ‖φ (p i)‖ ≤ 1) :
    ‖φ (∏ i, (1 - p i))‖ ≤ 2 ^ k - η := by
  have hM : 0 ≤ 2 ^ k - η := by
    have := hB.le_one hk
    have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
    linarith
  refine ContinuousLinearMap.opNorm_le_bound' _ hM fun x hx => ?_
  have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
  have hn : ‖((‖x‖⁻¹ : ℝ) : 𝕜)‖ = ‖x‖⁻¹ := by
    rw [RCLike.norm_ofReal, abs_of_pos (by positivity)]
  have h := norm_map_prod_apply_le φ hk hB hp h1 (((‖x‖⁻¹ : ℝ) : 𝕜) • x)
    (by rw [norm_smul, hn, inv_mul_cancel₀ hx])
  rw [map_smul, norm_smul, hn, inv_mul_le_iff₀ hxpos] at h
  linarith

/-- Pairwise commuting operators have pairwise commuting complements. -/
theorem pairwise_commute_one_sub {ι : Type*} {P : ι → Z →L[𝕜] Z}
    (hc : Pairwise fun i j => Commute (P i) (P j)) (s : Finset ι) :
    (s : Set ι).Pairwise (Function.onFun Commute fun i => 1 - P i) := fun _ _ _ _ hij =>
  ((Commute.one_left _).sub_left ((Commute.one_right _).sub_right (hc hij)))

/-- A commuting family of operators is the image of a family in a commutative algebra under an
injective algebra homomorphism. -/
private lemma exists_commutative_model {ι : Type*} (P : ι → Z →L[𝕜] Z)
    (hc : Pairwise fun i j => Commute (P i) (P j)) :
    ∃ (R : Type v) (_ : CommRing R) (_ : Algebra 𝕜 R) (φ : R →ₐ[𝕜] (Z →L[𝕜] Z)) (p : ι → R),
      Function.Injective φ ∧ ∀ i, φ (p i) = P i := by
  have hcomm : IsMulCommutative (Algebra.adjoin 𝕜 (Set.range P)) := by
    apply Algebra.isMulCommutative_adjoin
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    exact hc fun h => hij (by rw [h])
  let _ : CommRing ↥(Algebra.adjoin 𝕜 (Set.range P)) :=
    { (inferInstance : Ring ↥(Algebra.adjoin 𝕜 (Set.range P))) with
      mul_comm := fun a b => Subtype.ext (setLike_mul_comm a.2 b.2) }
  exact ⟨↥(Algebra.adjoin 𝕜 (Set.range P)), inferInstance, inferInstance,
    (Algebra.adjoin 𝕜 (Set.range P)).val, fun i => ⟨P i, Algebra.subset_adjoin ⟨i, rfl⟩⟩,
    Subtype.val_injective, fun _ => rfl⟩

/-- **Defect for commuting contractive idempotents.** Let `P i`, `i < k`, `k ≥ 1`, be pairwise
commuting idempotent operators of norm at most one on a normed space that is B-convex with
parameters `(k, η)`. Then `‖∏ i, (1 - P i)‖ ≤ 2 ^ k - η`. -/
theorem norm_noncommProd_one_sub_le {k : ℕ} (hk : 0 < k) {η : ℝ} (hB : IsBConvexWith Z k η)
    (P : Fin k → Z →L[𝕜] Z) (hc : Pairwise fun i j => Commute (P i) (P j))
    (hp : ∀ i, IsIdempotentElem (P i)) (h1 : ∀ i, ‖P i‖ ≤ 1) :
    ‖univ.noncommProd (fun i => 1 - P i) (pairwise_commute_one_sub hc univ)‖ ≤ 2 ^ k - η := by
  obtain ⟨R, _, _, φ, p, hφ, hpP⟩ := exists_commutative_model P hc
  have h := norm_map_prod_one_sub_le (φ : R →+* (Z →L[𝕜] Z)) hk hB (p := p)
    (fun i => hφ (by rw [map_mul, hpP, (hp i).eq]))
    (fun i => (congrArg norm (hpP i)).le.trans (h1 i))
  rwa [map_prod_eq_noncommProd (φ : R →+* (Z →L[𝕜] Z)) univ (g := fun i => 1 - P i)
    (fun i => by simp [hpP]) (pairwise_commute_one_sub hc univ)] at h

/-- **Defect for convex combinations, commutative form.** With `φ` as in
`norm_map_prod_one_sub_le`, let `e a` be a finite family of idempotents with `‖φ (e a)‖ ≤ 1` and
`c a ≥ 0` weights with sum one. Then the image of `(1 - ∑ a, c a • e a) ^ k` has norm at most
`2 ^ k - η`. -/
theorem norm_map_one_sub_convex_pow_le {R : Type*} [CommRing R] [Algebra 𝕜 R]
    (φ : R →ₐ[𝕜] (Z →L[𝕜] Z)) {k : ℕ} (hk : 0 < k) {η : ℝ} (hB : IsBConvexWith Z k η)
    {κ : Type*} [Fintype κ] {e : κ → R} (he : ∀ a, IsIdempotentElem (e a))
    (h1 : ∀ a, ‖φ (e a)‖ ≤ 1) {c : κ → ℝ} (hc : ∀ a, 0 ≤ c a) (hc1 : ∑ a, c a = 1) :
    ‖φ ((1 - ∑ a, (c a : 𝕜) • e a) ^ k)‖ ≤ 2 ^ k - η := by
  classical
  have e1 : (1 - ∑ a, (c a : 𝕜) • e a) = ∑ a, (c a : 𝕜) • (1 - e a) := by
    simp_rw [smul_sub, sum_sub_distrib, ← sum_smul, ← RCLike.ofReal_sum, hc1]
    simp
  have e2 : (1 - ∑ a, (c a : 𝕜) • e a) ^ k
      = ∑ f : Fin k → κ, (((∏ i, c (f i) : ℝ)) : 𝕜) • ∏ i, (1 - e (f i)) := by
    rw [e1, sum_pow', Fintype.piFinset_univ]
    refine sum_congr rfl fun f _ => ?_
    simp only [Algebra.smul_def, prod_mul_distrib]
    rw [RCLike.ofReal_prod, map_prod]
  rw [e2, map_sum]
  calc ‖∑ f : Fin k → κ, φ ((((∏ i, c (f i) : ℝ)) : 𝕜) • ∏ i, (1 - e (f i)))‖
      ≤ ∑ f : Fin k → κ, (∏ i, c (f i)) * (2 ^ k - η) := by
        refine norm_sum_le_of_le _ fun f _ => ?_
        rw [map_smul, norm_smul, RCLike.norm_ofReal,
          abs_of_nonneg (prod_nonneg fun i _ => hc (f i))]
        gcongr
        · exact prod_nonneg fun i _ => hc (f i)
        · exact norm_map_prod_one_sub_le (φ : R →+* (Z →L[𝕜] Z)) hk hB (fun i => he (f i))
            fun i => h1 (f i)
    _ = 2 ^ k - η := by
        have : ∑ f : Fin k → κ, ∏ i, c (f i) = 1 := by
          have h := sum_pow' (univ : Finset κ) c k
          rw [Fintype.piFinset_univ, hc1, one_pow] at h
          exact h.symm
        rw [← sum_mul, this, one_mul]

/-- **Defect for convex combinations of commuting contractive idempotents.** Let `E a` be a finite
family of pairwise commuting idempotent operators of norm at most one on a normed space that is
B-convex with parameters `(k, η)`, `k ≥ 1`, and let `c a ≥ 0` have sum one. Then
`‖(1 - ∑ a, c a • E a) ^ k‖ ≤ 2 ^ k - η`. -/
theorem norm_one_sub_convex_pow_le {k : ℕ} (hk : 0 < k) {η : ℝ} (hB : IsBConvexWith Z k η)
    {κ : Type*} [Fintype κ] (E : κ → Z →L[𝕜] Z) (hcomm : Pairwise fun a b => Commute (E a) (E b))
    (he : ∀ a, IsIdempotentElem (E a)) (h1 : ∀ a, ‖E a‖ ≤ 1) {c : κ → ℝ} (hc : ∀ a, 0 ≤ c a)
    (hc1 : ∑ a, c a = 1) :
    ‖(1 - ∑ a, (c a : 𝕜) • E a) ^ k‖ ≤ 2 ^ k - η := by
  obtain ⟨R, _, _, φ, e, hφ, heE⟩ := exists_commutative_model E hcomm
  have h := norm_map_one_sub_convex_pow_le φ hk hB (e := e)
    (fun i => hφ (by rw [map_mul, heE, (he i).eq])) (fun i => (congrArg norm (heE i)).le.trans (h1 i))
    hc hc1
  simpa only [map_pow, map_sub, map_one, map_sum, map_smul, heE] using h

end CosineNormGapAndPisier.CommutingProjectionDefect
