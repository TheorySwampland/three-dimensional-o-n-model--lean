module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Plan

/-! Move both the magnetic field and the public randomization.
The identity holds before the exterior pairing is selected. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report

open Critical MeasureTheory Filter QFTInfra.Foundation Stress
open Stress.Fixed.Construction.Response.Root (Weight)
open Stress.Shear.Net.Law (Table ValidPlan plan reading)

variable {I A : Type} [Fintype I] [MeasurableSpace A]
    {μ : FieldLaw 2} {D E : A → Table I} {x y : Point 2} {r c B M L L' : ℝ}
    {w v : A → Weight I} {P : Measure A} [IsProbabilityMeasure P]
    {θ : Field 2 → Field 2} {τ : A ≃ᵐ A}

theorem plan_map (h : ValidPlan μ D x r c B M L w) (h' : ValidPlan μ E y r c B M L' v)
    (hm : FirstZero.RegularLaw μ) (hτ : MeasurePreserving τ P P)
    (hθ : MeasurePreserving θ μ.toMeasure μ.toMeasure)
    (ht : ∀ a ω, (D a).rootRead μ M (w a) (θ ω) =
      (E (τ a)).rootRead μ M (v (τ a)) ω) (t : ℝ) :
    Lp.compMeasurePreservingₗᵢ ℝ θ hθ (plan μ P D M t w) = plan μ P E M t v := by
  let Lθ := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ θ hθ
  have he (a) : Lθ (reading μ (D a) M (w a)) = reading μ (E (τ a)) M (v (τ a)) := by
    let F := (D a).rootRead μ M (w a)
    have hi : (∫ ω, F ω ∂μ.toMeasure) = ∫ ω, F (θ ω) ∂μ.toMeasure := by
      have hs : AEStronglyMeasurable F (μ.toMeasure.map θ) :=
        hθ.map_eq.symm ▸ (h.realizes hm a).memLp.aestronglyMeasurable
      exact (congrArg (fun ρ => ∫ ω, F ω ∂ρ) hθ.map_eq.symm).trans
        (integral_map hθ.measurable.aemeasurable hs)
    simp only [F,ht] at hi
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (reading μ (D a) M (w a)) hθ,
      hθ.quasiMeasurePreserving.ae (h.reading_ae hm a),
      h'.reading_ae hm (τ a)] with ω h₁ h₂ h₃
    exact h₁.trans (h₂.trans ((congrArg₂ (· - ·) (ht a ω) hi).trans h₃.symm))
  unfold plan
  rw [map_smul]
  refine congrArg (t • ·) ?_
  refine (Lθ.toContinuousLinearMap.integral_comp_comm (h.average_bound hm P).1).symm.trans ?_
  rw [← hτ.integral_comp' (fun a => reading μ (E a) M (v a))]
  exact integral_congr_ae (Eventually.of_forall he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report
