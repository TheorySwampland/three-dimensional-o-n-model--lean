module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Canonical

/-! The two real square-integrable readings can be interchanged by polarizing the same positive complex reflection form. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror

open Finset MeasureTheory Critical Reference
open Reference.Reflection (FinitePositive)
open Recovery.Layer.Match
open Equator.Rigid (normalizedLaw)
open scoped Classical ComplexConjugate

variable {I : Type} {μ : FieldLaw 2} {u v : I → SpinTest 2}
    {f g : (I → ℝ) → ℝ}

def cross (μ : FieldLaw 2) (u v : I → SpinTest 2) (f g : (I → ℝ) → ℝ) :=
  ∫ ω, f (Reference.Reflection.read v ω) * g (Reference.Reflection.read u ω) ∂μ.toMeasure

theorem switch (h : FinitePositive μ u v) (h₁ : Measurable f) (h₂ : Measurable g)
    (hf : MemLp f 2 (μ.toMeasure.map (Reference.Reflection.read u)))
    (hg : MemLp g 2 (μ.toMeasure.map (Reference.Reflection.read u))) :
    cross μ u v f g = cross μ u v g f := by
  let ν := μ.toMeasure.map (Reference.Reflection.read u)
  have hu : MeasurePreserving (Reference.Reflection.read u) μ.toMeasure ν := ⟨Reference.Reflection.measurable_read _,rfl⟩
  have hv : MeasurePreserving (Reference.Reflection.read v) μ.toMeasure ν := ⟨Reference.Reflection.measurable_read _,h.marginal.symm⟩
  let F (x : I → ℝ) := (f x:ℂ)+Complex.I*(g x:ℂ)
  have hm : Measurable F := h₁.complex_ofReal.add (h₂.complex_ofReal.const_mul _)
  have hn : MemLp F 2 ν := by
    apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
    have he : (fun x => ‖F x‖^2) = fun x => f x*f x + g x*g x := by
      funext x
      simp [F,Complex.sq_norm,Complex.normSq_apply]
    rw [he]
    exact (hf.integrable_mul hf).add (hg.integrable_mul hg)
  have hc : MemLp (fun x => conj (F x)) 2 ν :=
    hn.of_le (Complex.continuous_conj.measurable.comp hm).aestronglyMeasurable
      (.of_forall fun x => (Complex.norm_conj _).le)
  have hi := (hc.comp_measurePreserving hv).integrable_mul (hn.comp_measurePreserving hu)
  have ht := (h.extend F hn).1
  have him : (∫ ω, (conj (F (Reference.Reflection.read v ω)) * F (Reference.Reflection.read u ω)).im ∂μ.toMeasure) = 0 :=
    (integral_im hi).trans ht
  have he (ω : Field 2) : (conj (F (Reference.Reflection.read v ω)) * F (Reference.Reflection.read u ω)).im =
      f (Reference.Reflection.read v ω) * g (Reference.Reflection.read u ω) - g (Reference.Reflection.read v ω) * f (Reference.Reflection.read u ω) := by
    simp [F,Complex.mul_im,sub_eq_add_neg]
  simp_rw [he] at him
  erw [integral_sub ((hf.comp_measurePreserving hv).integrable_mul (hg.comp_measurePreserving hu))
    ((hg.comp_measurePreserving hv).integrable_mul (hf.comp_measurePreserving hu))] at him
  exact sub_eq_zero.mp him

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror
end
