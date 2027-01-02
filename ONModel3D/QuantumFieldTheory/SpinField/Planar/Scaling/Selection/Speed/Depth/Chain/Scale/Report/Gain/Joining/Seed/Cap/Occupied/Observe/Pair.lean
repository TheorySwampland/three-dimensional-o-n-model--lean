module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Observe.Transform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Borel.Raw.Actual

/-! The product of two moving states gives a measurable reading against the raw kernel. The two probes are reduced to one monomial on the disjoint union of the alphabets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Observe

open Network Network.Flow Network.Flow.Mark Spherical
open Spherical.Mixed.Borel.Raw
open Critical.Interaction (Kernel)
open scoped Classical

variable {X : Type} [MeasurableSpace X] {K : Kernel 2} {δ : ℝ}

theorem paired (hx : Spherical.Moment.Exchangeable K)
    (hc : ∀ n l, ContinuousOn (K n l) {x | Function.Injective x})
    {f g : X → Space ℝ} (hf : Moving f) (hg : Moving g) :
    Measurable (fun x => Grade.law K δ (f x*g x)) := by
  refine hf (fun x => (Grade.law K δ).comp (LinearMap.mulRight ℝ (g x))) ?_
  intro α u hu s
  refine hg (fun x => (Grade.law K δ).comp
    (LinearMap.mul ℝ _ (s.map (token ℝ ∘ u x)).prod)) ?_
  intro β v hv t
  let y : X → α ⊕ β → Leg := fun x => Sum.elim (u x) (v x)
  have hy : ∀ i, Measurable fun x => y x i := by
    rintro (i|i)
    · exact hu i
    exact hv i
  have hm := Spherical.Mixed.Borel.Raw.moment (δ := δ) hx hc hy
    (s.map Sum.inl + t.map Sum.inr)
  simp only [Multiset.map_add,Multiset.map_map,Multiset.prod_add] at hm
  exact hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Observe
end
