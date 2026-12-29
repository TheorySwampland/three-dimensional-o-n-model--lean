module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Color.Trace
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Local.Distance

/-! Strong convergence of the slab vectors is ordinary mean-square convergence of their real readings. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Color

open Critical Filter MeasureTheory
open Critical.Rotation (Plane)
open scoped ContDiff Topology

variable {Q : FieldLaw 2} {M : MomentFamily 2} {ψ : Plane → ℝ}

theorem slab_meanSquare (hm : RepresentsMoments Q M) (i : Fin (2 : ℕ+))
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    {Y : Recovery.Plane.space Q}
    (hY : Tendsto (fun n => fieldLeg hm i (slabTest n hψ hc)) atTop (𝓝 Y.val))
    {X : Field 2 → ℝ} (hX : ⇑Y.val =ᵐ[Q.toMeasure] fun w => (X w : ℂ)) :
    Tendsto (fun n => ∫ w : Field 2, (w (componentTest i (slabTest n hψ hc)) - X w)^2 ∂Q.toMeasure)
      atTop (𝓝 0) := by
  have h := (tendsto_iff_dist_tendsto_zero.mp hY).pow 2
  rw [zero_pow (by decide : (2 : ℕ) ≠ 0)] at h
  exact h.congr fun n => Recovery.Plane.Embedding.Local.cost (fieldLeg_apply hm i (slabTest n hψ hc)) hX

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Color
end
