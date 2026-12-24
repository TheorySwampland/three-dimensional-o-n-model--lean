module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick.Average
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! The two-point reading as an open path and the three connections of four
legs, uniform-phase-diagram/center/sign.md, lines 36–42. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick

open Function MeasureTheory Set
open scoped Topology

variable {V : Type*} [Fintype V] [DecidableEq V] {J : V → V → ℝ}

omit [Fintype V] in
theorem continuous_source {f : (V → ℝ) → ℝ} (hf : Continuous f) (k i : V) :
    Continuous ((fun x => if x = k then f else 0) i : (V → ℝ) → ℝ) := by
  change Continuous (if i = k then f else 0)
  split_ifs
  exacts [hf, continuous_zero]

omit [Fintype V] in
theorem source_apply (f : (V → ℝ) → ℝ) (k i : V) (r : V → ℝ) :
    ((if i = k then f else 0 : (V → ℝ) → ℝ)) r = if i = k then f r else 0 := by
  split_ifs <;> rfl

theorem pair_comm (i j : V) : pair J i j = pair J j i := by
  simp only [pair, mul_comm]

/-- The first step of the two-point reading. -/
theorem pair_eq (hJ : ∀ x y, J x y = J y x) (i j : V) :
    pair J i j = sweep i fun r => (if i = j then partition J r else 0) +
      ∑ x, J i x * pair J x j r := by
  have hd (ξ : V → ℝ) : HasDerivAt (fun t => update ξ i t j) (if j = i then 1 else 0) (ξ i) :=
    hasDerivAt_update_apply ξ i j _
  have h := average_leg (J := J) hJ (f := fun ξ => ξ j) (f' := fun _ => if j = i then 1 else 0)
    (continuous_apply j) continuous_const i hd
  rw [pair, h]
  congr 1
  funext r
  rw [average_add]
  congr 1
  · by_cases hij : i = j
    · simp [hij, partition]
    · have : j ≠ i := Ne.symm hij
      simp [hij, this, average]
  · simp only [Finset.mul_sum]
    rw [average_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [pair, ← average_const_mul]
    congr 1
    funext ξ
    ring

theorem pair_eq_path (hJ : ∀ x y, J x y = J y x) (i j : V) :
    pair J i j = path J (fun x => if x = j then partition J else 0) i := by
  refine path_unique (f := fun i => pair J i j) (continuous_source continuous_partition j)
    (fun i => continuous_pair i j) (fun i => ?_) i
  simp only [source_apply]
  exact pair_eq hJ i j

theorem pair_nonneg (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y) (i j : V) (r : V → ℝ) :
    0 ≤ pair J i j r := by
  rw [pair_eq_path hJ]
  refine path_nonneg hJ0 (fun i r => ?_) i r
  rw [source_apply]
  split_ifs
  exacts [(partition_pos r).le, le_rfl]

theorem continuous_four (i k j l : V) : Continuous (four J i k j l) :=
  continuous_path (continuous_source (continuous_pair j l) k) i

/-- The first step of the path which leaves `i`, with the other path fixed. -/
theorem four_eq (i k j l : V) :
    four J i k j l = sweep i fun r => (if i = k then pair J j l r else 0) +
      ∑ x, J i x * four J x k j l r := by
  have h := path_eq (J := J) (continuous_source (continuous_pair (J := J) j l) k) i
  simp only [source_apply] at h
  exact h

theorem four_nonneg (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y) (i k j l : V)
    (r : V → ℝ) : 0 ≤ four J i k j l r := by
  refine path_nonneg hJ0 (fun i r => ?_) i r
  rw [source_apply]
  split_ifs
  exacts [pair_nonneg hJ hJ0 j l r, le_rfl]

theorem four_comm_right (i k j l : V) : four J i k j l = four J i k l j := by
  rw [four, four, pair_comm]

/-- Four legs are connected in exactly one of three ways. -/
theorem average_four (hJ : ∀ x y, J x y = J y x) (i j k l : V) (r : V → ℝ) :
    average J (fun ξ => ξ i * (ξ j * (ξ k * ξ l))) r =
      four J i j k l r + four J i k j l r + four J i l j k r := by
  let F (i : V) (r : V → ℝ) := average J (fun ξ => ξ i * (ξ j * (ξ k * ξ l))) r
  let g (i : V) : (V → ℝ) → ℝ := fun r => (if i = j then pair J k l r else 0) +
    (if i = k then pair J j l r else 0) + (if i = l then pair J j k r else 0)
  have hite (a b c d : V) : Continuous fun r => if a = b then pair J c d r else 0 := by
    split_ifs
    exacts [continuous_pair c d, continuous_const]
  have hg (i) : Continuous (g i) := ((hite _ _ _ _).add (hite _ _ _ _)).add (hite _ _ _ _)
  have hx (a : V) : Continuous fun ξ : V → ℝ => ξ a := continuous_apply a
  have hF (i) : Continuous (F i) := continuous_average
    ((hx i).mul ((hx j).mul ((hx k).mul (hx l))))
  have h1 (i) : F i = sweep i fun r => g i r + ∑ x, J i x * F x r := by
    let δ (a : V) : ℝ := if a = i then 1 else 0
    have hd (ξ : V → ℝ) : HasDerivAt (fun t => update ξ i t j * (update ξ i t k * update ξ i t l))
        (δ j * (ξ k * ξ l) + ξ j * (δ k * ξ l + ξ k * δ l)) (ξ i) := by
      have := (hasDerivAt_update_apply ξ i j (ξ i)).fun_mul
        ((hasDerivAt_update_apply ξ i k (ξ i)).fun_mul (hasDerivAt_update_apply ξ i l (ξ i)))
      simpa only [update_eq_self] using this
    have h := average_leg (J := J) hJ (f := fun ξ => ξ j * (ξ k * ξ l))
      (f' := fun ξ => δ j * (ξ k * ξ l) + ξ j * (δ k * ξ l + ξ k * δ l))
      ((hx j).mul ((hx k).mul (hx l))) (by fun_prop) i hd
    change average J _ = _
    rw [h]
    congr 1
    funext r
    rw [average_add]
    congr 1
    · have e : (fun ξ : V → ℝ => δ j * (ξ k * ξ l) + ξ j * (δ k * ξ l + ξ k * δ l)) =
          fun ξ => δ j * (ξ k * ξ l) + δ k * (ξ j * ξ l) + δ l * (ξ j * ξ k) := by
        funext ξ
        ring
      rw [e, average_add, average_add, average_const_mul, average_const_mul, average_const_mul]
      simp only [g, δ, eq_comm (a := i), ite_mul, one_mul, zero_mul]
      rfl
    · simp only [Finset.mul_sum]
      rw [average_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← average_const_mul]
      congr 1
      funext ξ
      ring
  let H (i : V) (r : V → ℝ) := four J i j k l r + four J i k j l r + four J i l j k r
  have hH (i) : Continuous (H i) :=
    ((continuous_four i j k l).add (continuous_four i k j l)).add (continuous_four i l j k)
  have h2 (i) : H i = sweep i fun r => g i r + ∑ x, J i x * H x r := by
    let s (a b c d : V) : (V → ℝ) → ℝ := fun r => (if a = b then pair J c d r else 0) +
      ∑ x, J a x * four J x b c d r
    have hs (a b c d : V) : Continuous (s a b c d) := (hite _ _ _ _).add
      (continuous_finsetSum _ fun x _ => continuous_const.mul (continuous_four x b c d))
    have he : (fun r => g i r + ∑ x, J i x * H x r) =
        fun r => (s i j k l r + s i k j l r) + s i l j k r := by
      funext r
      simp only [g, s, H, mul_add, Finset.sum_add_distrib]
      ring
    rw [he, sweep_add (f := fun r => s i j k l r + s i k j l r) (g := s i l j k) i
      ((hs _ _ _ _).add (hs _ _ _ _)) (hs _ _ _ _), sweep_add i (hs _ _ _ _) (hs _ _ _ _)]
    funext r
    change four J i j k l r + four J i k j l r + four J i l j k r = _
    rw [four_eq i j k l, four_eq i k j l, four_eq i l j k]
  exact congrFun ((path_unique (J := J) hg hF h1 i).trans (path_unique (J := J) hg hH h2 i).symm) r

omit [Fintype V] in
theorem sweep_comm (i j : V) {f : (V → ℝ) → ℝ} (hf : Continuous f) :
    sweep i (sweep j f) = sweep j (sweep i f) := by
  by_cases h : i = j
  · rw [h]
  funext r
  have e1 : sweep i (sweep j f) r = r i * r j *
      ∫ s in (0:ℝ)..r i, ∫ t in (0:ℝ)..r j, f (update (update r i s) j t) := by
    simp only [sweep, update_of_ne (Ne.symm h), intervalIntegral.integral_const_mul]
    ring
  have e2 : sweep j (sweep i f) r = r i * r j *
      ∫ t in (0:ℝ)..r j, ∫ s in (0:ℝ)..r i, f (update (update r i s) j t) := by
    simp only [sweep, update_of_ne h, intervalIntegral.integral_const_mul]
    simp only [update_comm h]
    ring
  rw [e1, e2]
  congr 1
  refine MeasureTheory.intervalIntegral_intervalIntegral_swap ?_
  have hc : Continuous (uncurry fun s t : ℝ => f (update (update r i s) j t)) :=
    hf.comp (((continuous_const (y := r)).update i (continuous_fst (X := ℝ) (Y := ℝ))).update j
      continuous_snd)
  exact (hc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

omit [Fintype V] in
theorem sweep_linear {ι : Type*} [Fintype ι] (i : V) (c₀ : ℝ) (c : ι → ℝ) {f₀ : (V → ℝ) → ℝ}
    {f : ι → (V → ℝ) → ℝ} (h₀ : Continuous f₀) (hf : ∀ x, Continuous (f x)) :
    sweep i (fun r => c₀ * f₀ r + ∑ x, c x * f x r) =
      fun r => c₀ * sweep i f₀ r + ∑ x, c x * sweep i (f x) r := by
  have h1 : Continuous fun r => c₀ * f₀ r := continuous_const.mul h₀
  have h2 (x : ι) : Continuous fun r => c x * f x r := continuous_const.mul (hf x)
  rw [sweep_add i h1 (continuous_finsetSum _ fun x _ => h2 x), sweep_const_mul,
    sweep_sum i Finset.univ h2]
  simp only [sweep_const_mul]

/-- The two open paths can be read in either order. -/
theorem four_swap (hJ : ∀ x y, J x y = J y x) (i k j l : V) : four J i k j l = four J j l i k := by
  let δ (a b : V) : ℝ := if a = b then 1 else 0
  have hδ (a b : V) (x : ℝ) : (if a = b then x else 0) = δ a b * x := by
    simp only [δ, ite_mul, one_mul, zero_mul]
  let X' (i j : V) : (V → ℝ) → ℝ := sweep j fun r =>
    δ j l * pair J i k r + ∑ y, J j y * four J i k y l r
  have hP (a b : V) := continuous_pair (J := J) a b
  have hQ (a b c d : V) := continuous_four (J := J) a b c d
  have hS {c₀ : ℝ} {c : V → ℝ} {f₀ : (V → ℝ) → ℝ} {f : V → (V → ℝ) → ℝ} (h₀ : Continuous f₀)
      (hf : ∀ x, Continuous (f x)) : Continuous fun r => c₀ * f₀ r + ∑ x, c x * f x r :=
    (continuous_const.mul h₀).add (continuous_finsetSum _ fun x _ => continuous_const.mul (hf x))
  have eP (a b : V) : pair J a b = sweep a fun r =>
      δ a b * partition J r + ∑ x, J a x * pair J x b r := by
    rw [pair_eq hJ a b]
    simp only [hδ]
  have eQ (a b c d : V) : four J a b c d = sweep a fun r =>
      δ a b * pair J c d r + ∑ x, J a x * four J x b c d r := by
    rw [four_eq a b c d]
    simp only [hδ]
  have hX' (i j) : Continuous (X' i j) := continuous_sweep j (hS (hP i k) fun y => hQ i k y l)
  have key (i j : V) : X' i j = sweep i fun r => δ i k * pair J j l r + ∑ x, J i x * X' x j r := by
    have hA1 : Continuous fun r => δ j l * partition J r + ∑ y, J j y * pair J y l r :=
      hS continuous_partition fun y => hP y l
    have hA2 (x : V) : Continuous fun r => δ j l * pair J x k r + ∑ y, J j y * four J x k y l r :=
      hS (hP x k) fun y => hQ x k y l
    have hB1 : Continuous fun r => δ i k * partition J r + ∑ x, J i x * pair J x k r :=
      hS continuous_partition fun y => hP y k
    have hB2 (y : V) : Continuous fun r => δ i k * pair J y l r + ∑ x, J i x * four J x k y l r :=
      hS (hP y l) fun x => hQ x k y l
    have r1 : (fun r => δ i k * pair J j l r + ∑ x, J i x * X' x j r) =
        sweep j fun r => δ i k * (δ j l * partition J r + ∑ y, J j y * pair J y l r) +
          ∑ x, J i x * (δ j l * pair J x k r + ∑ y, J j y * four J x k y l r) := by
      rw [sweep_linear j (δ i k) (J i) hA1 hA2]
      rw [← eP j l]
    have r2 : X' i j = sweep j (sweep i fun r =>
        δ j l * (δ i k * partition J r + ∑ x, J i x * pair J x k r) +
          ∑ y, J j y * (δ i k * pair J y l r + ∑ x, J i x * four J x k y l r)) := by
      rw [sweep_linear i (δ j l) (J j) hB1 hB2]
      simp only [← eP i k, ← eQ i k _ l]
      rfl
    rw [r1, r2, sweep_comm i j (hS hA1 hA2)]
    congr 2
    funext r
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    have e1 : ∑ y, ∑ x, J j y * (J i x * four J x k y l r) =
        ∑ x, ∑ y, J i x * (J j y * four J x k y l r) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    have e2 : ∑ x, δ j l * (J i x * pair J x k r) = ∑ x, J i x * (δ j l * pair J x k r) :=
      Finset.sum_congr rfl fun x _ => by ring
    have e3 : ∑ y, J j y * (δ i k * pair J y l r) = ∑ y, δ i k * (J j y * pair J y l r) :=
      Finset.sum_congr rfl fun x _ => by ring
    rw [e1, e2, e3]
    ring
  have hX (i j : V) : X' i j = four J i k j l := by
    refine path_unique (f := fun i => X' i j) (continuous_source (hP j l) k)
      (fun i => hX' i j) (fun i => ?_) i
    simp only [source_apply, hδ]
    exact key i j
  refine path_unique (f := fun j => four J i k j l) (continuous_source (hP i k) l)
    (fun j => hQ i k j l) (fun j => ?_) j
  simp only [source_apply, hδ]
  exact (hX i j).symm

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick
end
