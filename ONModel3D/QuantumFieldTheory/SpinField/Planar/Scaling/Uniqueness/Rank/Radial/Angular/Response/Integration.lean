module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Zone.Square

/-! Integrating the measured insertion over its outer windows leaves
a scalar response depending only on the incoming coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable {n m : ℕ} {ι : Type*} {l : Filter ι}
    {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}

theorem Report.restrict_first {F : ι → X × Y → ℝ} {f : X × Y → ℝ} [SFinite μ] [SFinite ν]
    (h : Report l (μ.prod ν) F f) {S : Set X} (hm : MeasurableSet S)
    (hF : ∀ i p, p.1 ∉ S → F i p = 0) (hf : ∀ p, p.1 ∉ S → f p = 0) :
    Report l ((μ.restrict S).prod ν) F f := by
  let T := S ×ˢ (Set.univ : Set Y)
  have ht : MeasurableSet T := hm.prod MeasurableSet.univ
  have he : (μ.restrict S).prod ν = (μ.prod ν).restrict T :=
    Measure.restrict_prod_eq_prod_univ S
  have hi {g : X × Y → ℝ} (hg : ∀ p, p.1 ∉ S → g p = 0) : T.indicator g = g := by
    ext p
    by_cases hp : p.1 ∈ S
    · exact Set.indicator_of_mem (show p ∈ T from ⟨hp,Set.mem_univ _⟩) _
    rw [Set.indicator_of_notMem (show p ∉ T from fun h => hp h.1),hg p hp]
  refine ⟨?_,?_,?_⟩
  · rw [he]
    change IntegrableOn f T (μ.prod ν)
    rw [← integrable_indicator_iff ht,hi hf]
    exact h.integrable
  · filter_upwards [h.eventual] with i hi'
    rw [he]
    change IntegrableOn (F i) T (μ.prod ν)
    rw [← integrable_indicator_iff ht,hi (hF i)]
    exact hi'
  simpa only [he,← integral_indicator ht,hi hf,hi (hF _)] using h.limit

theorem Report.collapse {F : ι → X × Y → ℝ} {f : X × Y → ℝ}
    [SFinite μ] [SFinite ν] (h : Report l (μ.prod ν) F f) :
    Report l ν (fun i y => ∫ x, F i (x,y) ∂μ) (fun y => ∫ x, f (x,y) ∂μ) := by
  refine ⟨h.integrable.integral_prod_right,h.eventual.mono fun _ hi => hi.integral_prod_right,?_⟩
  rw [← integral_prod_symm f h.integrable]
  apply h.limit.congr'
  exact h.eventual.mono fun i hi => integral_prod_symm (F i) hi

theorem WindowWeight.transport {Y : Type} [TopologicalSpace Y]
    (Z : Set Y) (hZ : IsCompact Z) (j : Y → Config 2 n) (k : Config 2 n → Y)
    (hj : Continuous j) (hk : Continuous k) (he : ∀ u, j (k u) = u)
    (hU : ∀ y ∈ Z, ∀ i, j y i ∈ punctured)
    {w : Y → ℝ} (hw : Continuous w) (hs : tsupport w ⊆ Z) :
    WindowWeight (w ∘ k) := by
  have hs' : tsupport (w ∘ k) ⊆ j '' Z := by
    apply closure_minimal ?_ (hZ.image hj).isClosed
    intro u hu
    exact ⟨k u,hs (subset_tsupport _ hu),he u⟩
  refine ⟨hw.comp hk,(hZ.image hj).of_isClosed_subset (isClosed_tsupport _) hs',?_⟩
  intro u hu i
  obtain ⟨y,hy,rfl⟩ := hs' hu
  exact hU y hy i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response
end
