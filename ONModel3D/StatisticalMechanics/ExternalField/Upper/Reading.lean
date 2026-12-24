module

public import ONModel3D.StatisticalMechanics.ExternalField.Upper.Law

/-! Window factors change the two profiles of the free action. A product
of translated factors is therefore a difference of pressures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Upper

open Filter MeasureTheory
open scoped InnerProductSpace Topology

variable {N : ℕ+}

theorem continuous_action (β : ℝ) (Λ : Finset Site) (w A : Profile N) :
    Continuous (action β Λ w A) := by
  have hs : Continuous (source Λ w A) := by
    have hc (x : ↥Λ) (j : Fin N) : Continuous fun η : Pattern N Λ => (η x).val j :=
      (EuclideanSpace.proj j).continuous.comp
        (continuous_subtypeVal.comp (continuous_apply x))
    exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun j _ =>
      (continuous_const.mul (hc x j)).sub (continuous_const.mul ((hc x j).pow 2))
  refine Continuous.add (continuous_const.mul (continuous_finsetSum _ fun b _ => ?_)) hs
  have hu (x : Site) : Continuous fun η : Pattern N Λ => field Λ 0 η x := by
    by_cases hx : x ∈ Λ
    · simp only [field,dite_eq_left hx]
      exact continuous_subtypeVal.comp (continuous_apply _)
    · simp only [field,dite_eq_right hx]
      exact continuous_const
  exact (hu _).inner (𝕜 := ℝ) (hu _)

theorem source_add (Λ : Finset Site) (w A z l : Profile N) (η : Pattern N Λ) :
    source Λ (w+z) (A+l) η = source Λ w A η + source Λ z l η := by
  simp only [source,Pi.add_apply,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => by ring

theorem source_sum (Λ T : Finset Site) (z l : Site → Profile N) (η : Pattern N Λ) :
    source Λ (∑ x ∈ T, z x) (∑ x ∈ T, l x) η = ∑ x ∈ T, source Λ (z x) (l x) η := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [source]
  | @insert x T hx ih => rw [Finset.sum_insert hx,Finset.sum_insert hx,source_add,ih,
      Finset.sum_insert hx]

/-- The mean of an exponential of a source is a difference of pressures. -/
theorem mean_exp_source (β : ℝ) (Λ : Finset Site) (w z l : Profile N) :
    LeeYang.mean (action β Λ w 0) (fun η => Real.exp (source Λ z l η)) =
      Real.exp (pressure β Λ (w+z) l - pressure β Λ w 0) := by
  have hp (A B : Profile N) := LeeYang.partition_pos (continuous_action β Λ A B)
  rw [pressure,pressure,Real.exp_sub,Real.exp_log (hp _ _),Real.exp_log (hp _ _),LeeYang.mean]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun η => ?_)
  have hs := source_add Λ w 0 z l η
  rw [zero_add] at hs
  change Real.exp _ * Real.exp _ = Real.exp _
  rw [← Real.exp_add]
  simp only [action,hs]
  ring_nf

variable {S Λ : Finset Site} {z l : Profile N}

/-- Only a filling inside the region is read. -/
theorem windowSource_shift (hz : ∀ x ∉ S, z x = 0) (hl : ∀ x ∉ S, l x = 0) {x : Site}
    (hs : move x S ⊆ Λ) (σ : SpinConfiguration N) (η : Pattern N Λ) :
    windowSource S z l (shift x (fillRegion Λ σ η)) = source Λ (moved x z) (moved x l) η := by
  let f (y : Site) : ℝ := ∑ j, (moved x z y j * (fillRegion Λ σ η y).val j -
    moved x l y j * ((fillRegion Λ σ η y).val j)^2)
  have h1 : source Λ (moved x z) (moved x l) η = ∑ y ∈ Λ, f y := by
    rw [← Finset.sum_coe_sort Λ f]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [f,fillRegion,dite_eq_left y.property]
  have h2 : (∑ y ∈ move x S, f y) = ∑ y ∈ Λ, f y := by
    refine Finset.sum_subset hs fun y _ hy => ?_
    have hy' : y - x ∉ S := fun hm => hy (by simpa using (mem_move x (y-x)).mpr hm)
    simp [f,moved,hz _ hy',hl _ hy']
  rw [h1,← h2,move,Finset.sum_map]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp [f,moved,shift]

theorem prod_windowTest (hz : ∀ x ∉ S, z x = 0) (hl : ∀ x ∉ S, l x = 0) {T : Finset Site}
    (hs : ∀ x ∈ T, move x S ⊆ Λ) (σ : SpinConfiguration N) (η : Pattern N Λ) :
    (∏ x ∈ T, windowTest S z l (shift x (fillRegion Λ σ η))) =
      Real.exp (source Λ (∑ x ∈ T, moved x z) (∑ x ∈ T, moved x l) η) := by
  rw [source_sum,Real.exp_sum]
  exact Finset.prod_congr rfl fun x hx => congrArg Real.exp (windowSource_shift hz hl (hs x hx) σ η)

/-- Products of translated window factors in the free region. -/
theorem expectation_prod (β : ℝ) (e : Fin N) (h : ℝ) (hz : ∀ x ∉ S, z x = 0)
    (hl : ∀ x ∉ S, l x = 0) {T : Finset Site} (hs : ∀ x ∈ T, move x S ⊆ Λ)
    (σ : SpinConfiguration N) :
    fieldExpectation β (unit e) h Λ 0
        (fun η => ∏ x ∈ T, windowTest S z l (shift x (fillRegion Λ σ η))) =
      Real.exp (pressure β Λ (axial e h + ∑ x ∈ T, moved x z) (∑ x ∈ T, moved x l) -
        pressure β Λ (axial e h) 0) := by
  simp only [prod_windowTest hz hl hs]
  rw [fieldExpectation_free,mean_exp_source]

/-- A single translated window factor in the free region. -/
theorem expectation_window (β : ℝ) (e : Fin N) (h : ℝ) (hz : ∀ x ∉ S, z x = 0)
    (hl : ∀ x ∉ S, l x = 0) {x : Site} (hs : move x S ⊆ Λ) (σ : SpinConfiguration N) :
    fieldExpectation β (unit e) h Λ 0 (fun η => windowTest S z l (shift x (fillRegion Λ σ η))) =
      Real.exp (gain β e h Λ (moved x z) (moved x l)) := by
  have hh := expectation_prod β e h hz hl (T := {x}) (by simpa using hs) σ
  simp only [Finset.prod_singleton,Finset.sum_singleton] at hh
  exact hh

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Upper
end
