module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Replacement
import Mathlib.Tactic.Ring

/-! Insert the boundary estimate into a product.
Each child set is disjoint from the older tasks retained outside. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier

open Finset MeasureTheory
open scoped Classical

variable {T Ω : Type} [MeasurableSpace Ω] {L : Layout T}
    {I O S : Finset T} {e : T} {b : ℕ} {μ ν : Measure Ω}
    {J g : T → Ω → ℝ} {f : Ω → ℝ} {q C ε B : ℝ}
    {X : Survey T Ω} {V : ℕ}

variable {θ : ℝ} {outside : Exterior Ω} {K : Ω → Measure Ω}
    [IsFiniteMeasure μ]

theorem Boundary.renew (h : Boundary X L μ e outside K)
    (hd : Detected X e θ K) (hθ : 0 < θ)
    (hj : ∀ i, Bounded (X.hit i)) (hf : Bounded (X.first e)) (hg : Bounded (X.second e))
    (hc : ∀ S ∈ X.choices e, Children L e S) :
    Replacement X L μ ν ε (8/θ) e := by
  intro I O he _ ha g hO
  let W := fun x => reading I X.hit x * reading O g x
  have hi : e ∉ I := fun hi => he (mem_union_left _ hi)
  have ho : e ∉ O := fun ho => he (mem_union_right _ ho)
  have hw : Bounded W :=
    (bounded_reading fun i _ => hj i).mul (bounded_reading fun i ho => (hO i ho).bounded)
  have hm : Measurable[outside.info] W := by
    have hi' : Measurable[outside.info] (reading I X.hit) :=
      I.measurable_fun_prod (f := X.hit) fun i hi' => h.raw i (ha i (mem_union_left _ hi'))
    have ho' : Measurable[outside.info] (reading O g) :=
      O.measurable_fun_prod (f := g) fun i ho' =>
        h.report i (ha i (mem_union_right _ ho')) _ (hO i ho').record
    exact hi'.mul ho'
  have hu : ∀ S ∈ X.choices e, Disjoint S I := fun S hs =>
    disjoint_left.mpr fun i hS hI =>
      L.no_self i ((hc S hs).keep i hS i (ha i (mem_union_left _ hI)))
  have hr (f : Ω → ℝ) :
      mixed μ X.hit (Function.update g e f) I (insert e O) = ∫ x, f x * W x ∂μ := by
    unfold mixed
    congr 1
    funext x
    rw [reading_update ho]
    unfold W
    ring
  have ht : (∑ S ∈ X.choices e, mixed μ X.hit g (S ∪ I) O) =
      ∑ S ∈ X.choices e, ∫ x, reading S X.hit x * W x ∂μ := by
    refine sum_congr rfl fun S hS => ?_
    unfold mixed
    congr 1
    funext x
    rw [reading_union (hu _ hS),mul_assoc]
  rw [hr,hr,ht]
  simpa only [mixed,reading_insert hi,mul_assoc,W] using h.charge hd hθ hj hf hg hw hm

variable [IsFiniteMeasure ν]

theorem Boundary.step (h : Boundary X L μ e outside K) (hd : Detected X e θ K)
    (hθ : 0 < θ) (hj : ∀ i, Bounded (X.hit i))
    (hf : Good X L μ ν ε e (X.first e)) (hg : Bounded (X.second e))
    (hr : X.report e (X.second e))
    (hp : (∫ x, X.second e x ∂reference L μ ν e) =
      ∫ x, alarm (X.choices e) X.hit x ∂reference L μ ν e)
    (hb : Budget (X.choices e) ε q (8/θ))
    (hc : ∀ S ∈ X.choices e, Children L e S) :
    Step X L μ ν ε q (8/θ) e := by
  have : IsFiniteMeasure (reference L μ ν e) := by
    unfold reference
    split <;> infer_instance
  exact ⟨hb,hc,hf,hr,hg,hp.trans_le (alarm_mean hj _),h.renew hd hθ hj hf.bounded hg hc⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier
end
