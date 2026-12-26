module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Law
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transfer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Deficit

/-! Fix a unit-variance test within the given law to classify the
original sequence of unit ratios. Nonzero Wightman entries pass from
the known probe reconstruction by the same positive change of unit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball

open Critical Critical.Interaction Collision NonGaussian Filter MeasureTheory QFTInfra.WightmanAxiom
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}

private theorem unit_test (hn : IsNondegenerate μ) :
    ∃ f : SpinTest 2, (∫ ω, (ω f)^2 ∂μ.toMeasure) = 1 := by
  let g : SpinTest 2 := componentTest 0 plateau
  let v := ∫ ω, (ω g)^2 ∂μ.toMeasure
  have hv : 0 < v := hn.2 0 plateau plateau_ne_zero
  refine ⟨(Real.sqrt v)⁻¹ • g, ?_⟩
  simp only [map_smul, smul_eq_mul, mul_pow, integral_const_mul]
  rw [inv_pow, Real.sq_sqrt hv.le]
  exact inv_mul_cancel₀ hv.ne'

theorem classify (h : Input ν S z μ Δ) (hr : Reconstructs μ M W) :
    ClassifiesNonzeroLimits ν z (fun a σ => (z a).val • S a σ) μ W := by
  intro a w η ha hw hn
  obtain ⟨f,hf⟩ := unit_test h.nondegenerate
  have hl := h.limit.1.comp (Ratio.tendsto_atBot_of_vanishing ha)
  obtain ⟨c,ht,hc⟩ := ratio_limit (r := fun j => (w (a j)).val / (z (a j)).val)
    hw hl hn hf (Eventually.of_forall fun j =>
      ⟨div_pos (w (a j)).property (z (a j)).property, by
        simpa only [changedLaw, law, Function.comp_apply, smul_smul,
          div_mul_cancel₀ _ (z (a j)).property.ne'] using law_change ν h.raw z w (a j)⟩)
  refine ⟨c,ht,hc,?_⟩
  rw [(hc c).mpr rfl]
  have hrec := reconstructs_smul hr c
  refine ⟨⟨_,_,hrec⟩, fun T V hV => ?_⟩
  rw [reconstructs_unique hV hrec]
  exact fun _ _ _ => rfl

theorem nonzero (h : Input ν S z μ Δ) (hr : Reconstructs μ M W) :
    HasNonzeroTwoPoint (N := 2) W ∧ HasNonzeroTruncatedFourPoint W := by
  obtain ⟨ρ,hl,hn,hv⟩ := full_probe_limit h.free h.raw plateau_ne_zero (full h)
  obtain ⟨_,_,_,_,hs,h₂,h₄⟩ := transfer h.free h.raw plateau_ne_zero hl hn hv
  obtain ⟨c,hc⟩ := competitors_multiple h.free h.raw plateau_ne_zero (full h)
    μ ρ (competing h) (competitor hl.1 hn)
  rw [hc] at hr
  rw [reconstructs_unique hr (reconstructs_smul hs c)]
  exact nonzero_smul h₂ h₄ c

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball
