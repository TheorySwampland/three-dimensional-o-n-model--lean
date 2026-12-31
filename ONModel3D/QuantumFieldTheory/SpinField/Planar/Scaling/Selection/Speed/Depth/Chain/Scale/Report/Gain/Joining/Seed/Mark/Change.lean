module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Mark.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Insert
import Mathlib.Tactic.Ring

/-! In the first generation the observed bad event is not a
threshold test. Restore its conditional expectation against all
other factors before using the boundary comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Mark

open Finset MeasureTheory ProbabilityTheory
open Shield Shield.Frontier
open scoped Classical ProbabilityTheory
variable {T Ω : Type} [MeasurableSpace Ω] {L : Frontier.Layout T}
    {e : T} {μ ν : Measure Ω} {X : Survey T Ω} {q θ δ ε B : ℝ}
    {K P R : Kernel Ω Ω} [IsMarkovKernel K] [IsMarkovKernel P] [IsMarkovKernel R]
    {f g : Ω → ℝ} {ex : Exterior Ω}

variable [IsFiniteMeasure μ]

def Restores (X : Survey T Ω) (μ : Measure Ω) (e : T) (ex : Exterior Ω)
    (K : Kernel Ω Ω) :=
  ∀ g : Ω → ℝ, Bounded g → Measurable[ex.info] g →
    (∫ x, (∫ y, X.hit e y ∂K x)*g x ∂μ) = ∫ x, X.hit e x * g x ∂μ

theorem exchange (h : Boundary X L μ e ex K) (hr : Restores X μ e ex K)
    (hj : ∀ j, Bounded (X.hit j)) (ha : Bounded (X.first e)) (hb : Bounded (X.second e))
    (hp : ∀ x, (∫ y, X.hit e y ∂K x) ≤ B * prediction X e K x)
    (hB : 0 ≤ B) (hg : Bounded g) (hm : Measurable[ex.info] g) :
    (∫ x, X.hit e x * g x ∂μ) ≤ B * ((∫ x, X.first e x * g x ∂μ) +
      (∫ x, X.second e x * g x ∂μ) +
      ∑ S ∈ X.choices e, ∫ x, reading S X.hit x * g x ∂μ) := by
  obtain ⟨hi,he⟩ := h.factor g hg hm
  rw [← hr g hg hm]
  have h₁ := (ha.mul hg).integrable μ
  have h₂ := (hb.mul hg).integrable μ
  have h₃ := ((bounded_alarm hj (X.choices e)).mul hg).integrable μ
  refine le_trans (integral_mono ((((hj e).average K).mul hg).integrable _) (hi.const_mul B)
    (fun x => ?_)) ?_
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hp x) (hg.lower x)
  rw [integral_const_mul,he]
  simp only [inside,add_mul]
  rw [integral_add (h₁.fun_add h₂) h₃,integral_add h₁ h₂]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (alarm_mul hj _ hg)) hB

theorem replacement (h : Boundary X L μ e ex K) (hr : Restores X μ e ex K)
    (hj : ∀ j, Bounded (X.hit j)) (hf : Bounded (X.first e)) (hg : Bounded (X.second e))
    (hp : ∀ x, (∫ y, X.hit e y ∂K x) ≤ B * prediction X e K x)
    (hB : 0 ≤ B) (hc : ∀ S ∈ X.choices e, Children L e S) :
    Replacement X L μ ν ε B e := by
  intro I O he _ ha g hO
  let W := fun x => reading I X.hit x * reading O g x
  have hi : e ∉ I := fun hi => he (mem_union_left _ hi)
  have ho : e ∉ O := fun ho => he (mem_union_right _ ho)
  have hw : Bounded W :=
    (bounded_reading fun i _ => hj i).mul (bounded_reading fun i ho => (hO i ho).bounded)
  have hm : Measurable[ex.info] W := by
    have hI : Measurable[ex.info] (reading I X.hit) :=
      I.measurable_fun_prod (f := X.hit) fun i hi' => h.raw i (ha i (mem_union_left _ hi'))
    have hO' : Measurable[ex.info] (reading O g) :=
      O.measurable_fun_prod (f := g) fun i ho' =>
        h.report i (ha i (mem_union_right _ ho')) _ (hO i ho').record
    exact hI.mul hO'
  have hu : ∀ S ∈ X.choices e, Disjoint S I := fun S hs =>
    disjoint_left.mpr fun i hS hI =>
      L.no_self i ((hc S hs).keep i hS i (ha i (mem_union_left _ hI)))
  have heq (f : Ω → ℝ) :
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
  rw [heq,heq,ht]
  simpa only [mixed,reading_insert hi,mul_assoc,W] using exchange h hr hj hf hg hp hB hw hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Mark
end
