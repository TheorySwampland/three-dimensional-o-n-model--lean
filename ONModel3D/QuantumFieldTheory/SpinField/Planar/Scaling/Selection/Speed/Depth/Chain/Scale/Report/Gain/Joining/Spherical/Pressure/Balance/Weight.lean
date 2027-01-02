module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Balance.Regular

/-! Averaging conjugate derivatives preserves the weighted estimate when
the center is reflected together with the input and output. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Balance

open Reference Reference.Tuning Finset Translation.Vacuum
open scoped Classical

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {R C L : ℝ}

variable (I : V ≃ₗᵢ[ℝ] V) (J : W ≃ₗᵢ[ℝ] W) (D : V → V →L[ℝ] W)

theorem variation_action (v u : V) :
    (mean I (push I J) D v - mean I (push I J) D 0) u =
      (2:ℝ)⁻¹ • ((D v - D 0) u + J ((D (I v) - D 0) (I u))) := by
  rw [mean,mean,map_zero,← smul_sub,add_sub_add_comm,← map_sub,_root_.smul_apply,
    _root_.add_apply,push_apply]

theorem weighted {X : Type} (F : X → X)
    (A : X → V ≃L[ℝ] V) (B : X → W ≃L[ℝ] W)
    (hA : ∀ x v, A (F x) (I v) = I (A x v)) (hB : ∀ x v, B x (J v) = J (B (F x) v))
    (h : ∀ x v, ‖v‖ ≤ R → ∀ u, ‖B x ((D v - D 0) u)‖ ≤ C * ‖v‖ * ‖A x u‖)
    (x : X) {v : V} (hv : ‖v‖ ≤ R) (u : V) :
    ‖B x ((mean I (push I J) D v - mean I (push I J) D 0) u)‖ ≤ C * ‖v‖ * ‖A x u‖ := by
  rw [variation_action,map_smul,map_add,hB]
  refine half_bound (h x v hv u) ?_
  have hh := h (F x) (I v) ((I.norm_map _).trans_le hv) (I u)
  rw [I.norm_map,hA,I.norm_map] at hh
  exact (J.norm_map _).trans_le hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Balance
end
