module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Gap

/-! The two sides of a cut cost at most the old integral when the inner side stops at the cut radius. Labels on either side may already have been discarded. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point radius)
open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

variable {z w : Space} {r s d : ℝ}

namespace Gap

variable {ι ι' : Type*} [Fintype ι] [Fintype ι'] {p : ι → Space} {a : ι → ℝ}
  {q : ι' → Space} {c : ι' → ℝ} {D : ℝ}


variable {β : Type*} [Fintype β] {x : β → Space} {t : β → ℝ}

omit [Fintype ι] [Fintype ι'] in
theorem separates (hp : ∀ i, dist (p i) z ≤ s) (hq : ∀ j, c j ≤ s → 3*s ≤ dist (q j) z)
    (hr : r ≤ s) : Disjoint (cover p a r) (cover q c r) := by
  apply disjoint_left.mpr
  intro y hy hy'
  obtain ⟨i,_,hi⟩ := mem_iUnion.mp hy
  obtain ⟨j,hj,hj'⟩ := mem_iUnion.mp hy'
  linarith only [hp i,hq j (hj.trans hr),mem_ball.mp hi,mem_ball.mp hj',hr,
    dist_triangle_left (q j) z y,dist_triangle y (p i) z]

omit [Fintype ι] [Fintype ι'] in
theorem cover_le (h : ∀ i, ∃ j, q j = p i ∧ c j ≤ a i) (r : ℝ) :
    cover p a r ⊆ cover q c r := by
  intro y hy
  obtain ⟨i,hi,hy⟩ := mem_iUnion.mp hy
  obtain ⟨j,hj,hc⟩ := h i
  exact mem_iUnion.mpr ⟨j,hc.trans hi,hj.symm ▸ hy⟩

theorem dominate (ha : ∀ i, 0 < a i) (hc : ∀ j, 0 < c j)
    (h : ∀ i, ∃ j, q j = p i ∧ c j ≤ a i) (D : ℝ) :
    total p a D ≤ total q c D :=
  integral_mono (integrable ha p D) (integrable hc q D) fun r =>
    div_le_div_of_nonneg_right (measureReal_mono (cover_le h r)) (by positivity)

theorem split (ha : ∀ i, 0 < a i) (hc : ∀ j, 0 < c j) (ht : ∀ k, 0 < t k)
    (hi : ∀ i, ∃ k, x k = p i ∧ t k ≤ a i)
    (hj : ∀ j, ∃ k, x k = q j ∧ t k ≤ c j)
    (hp : ∀ i, dist (p i) z ≤ s) (hq : ∀ j, c j ≤ s → 3*s ≤ dist (q j) z)
    (hs : s ≤ D) :
    total p a s + total q c D ≤ total x t D := by
  let f := (Ioc 0 s).indicator (density p a)
  have he : Ioc 0 s ∩ Ioc 0 D = Ioc 0 s := inter_eq_self_of_subset_left (Ioc_subset_Ioc_right hs)
  have hf : IntegrableOn f (Ioc 0 D) := by
    rw [IntegrableOn,integrable_indicator_iff measurableSet_Ioc,IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioc,he]
    exact integrable ha p s
  have hi' : total p a s = ∫ r in Ioc 0 D, f r := by
    rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,he]
    rfl
  rw [hi',total,total,← integral_add hf (integrable hc q D)]
  refine setIntegral_mono_on (hf.add (integrable hc q D)) (integrable ht x D)
    measurableSet_Ioc fun r _ => ?_
  by_cases h : r ∈ Ioc 0 s
  · rw [show f r = density p a r from indicator_of_mem h _,density,density,density,← add_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [mass,mass,← measureReal_union (separates hp hq h.2) (cover_measurable q c r)]
    exact measureReal_mono (union_subset (cover_le hi r) (cover_le hj r))
  rw [show f r = 0 from indicator_of_notMem h _,zero_add]
  exact div_le_div_of_nonneg_right (measureReal_mono (cover_le hj r)) (by positivity)

end Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
