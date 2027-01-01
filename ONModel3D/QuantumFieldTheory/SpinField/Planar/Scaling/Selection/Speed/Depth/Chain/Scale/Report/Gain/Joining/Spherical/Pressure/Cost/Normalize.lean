module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Complex
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rescaling each atom before complexification compensates the common normalization of the vacuum and each measured vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost


open Finset Real Acceleration.Scalar
open scoped Classical

variable {E F I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype I]
    {c B R : ℝ}

theorem normalize (L : ContinuousMultilinearMap ℝ (fun _ : I => E) F) (hc : 0 < c) :
    ∃ f : ContinuousMultilinearMap ℂ (fun _ : I => Hull E) (Hull F),
      ‖f‖ ≤ 2^(Fintype.card I) * (c^(Fintype.card I) * ‖L‖) ∧
      ∀ x : I → E, f (fun i => embed E (c⁻¹ • x i)) = embed F (L x) := by
  obtain ⟨f,hf,he⟩ := Projection.Registration.complexify (c^(Fintype.card I) • L)
  rw [norm_smul,Real.norm_of_nonneg (by positivity)] at hf
  refine ⟨f,hf,fun x => ?_⟩
  rw [he (fun i => c⁻¹ • x i),_root_.smul_apply,
    L.map_smul_univ (fun _ => c⁻¹) x,prod_const,card_univ,smul_smul,← mul_pow,
    mul_inv_cancel₀ hc.ne',one_pow,one_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost
end
