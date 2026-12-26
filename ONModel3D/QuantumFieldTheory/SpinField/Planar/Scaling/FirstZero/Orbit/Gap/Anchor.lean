module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Selected
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Gap
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split

/-! Move a strictly deficient pair to the origin, keeping its separation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Gap

open Collision QFTInfra.Foundation
open Pole (tip tip_ne_zero)

theorem anchor {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Δ : ℝ} {q : Cycle} (h : Selected ν S z μ Δ q) :
    ∃ (θ : Point 2) (b : ℝ), dist θ tip < 1/128 ∧ b < 2 ∧
      reading μ 2 0 θ = b * powerKernel Δ 0 θ ^ 2 := by
  obtain ⟨x,y,hx,hy,hxy,hgap⟩ :=
    h.toSample.near_gap h.strict tip_ne_zero.symm (by norm_num : (0:ℝ) < 1/256)
  have hp := sq_pos_of_pos (powerKernel_pos Δ hxy)
  have hs : 0 - (y-x) = x-y := by abel
  have hn : 0 ≠ y-x := (sub_ne_zero.mpr hxy.symm).symm
  refine ⟨y-x, reading μ 2 x y / powerKernel Δ x y ^ 2, ?_,
    (div_lt_iff₀ hp).mpr hgap, ?_⟩
  · have hd := dist_sub_sub_le y x tip 0
    rw [sub_zero] at hd
    linarith only [hx,hy,hd]
  · unfold powerKernel at hp
    rw [h.toSample.radial 2 hn, h.toSample.radial 2 hxy, powerKernel, powerKernel,
      hs, div_mul_cancel₀ _ hp.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Gap
