module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.General
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Gap
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split

/-! Move a strictly deficient pair to the origin, keeping its separation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Gap

open Collision QFTInfra.Foundation
open Pole (tip tip_ne_zero)

theorem anchor_at {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Γ : Ring.Gauge} {q : Cycle} (h : SelectedAt ν S z μ Γ q) :
    ∃ (θ : Point 2) (b : ℝ), dist θ tip < 1/128 ∧ b < 2 ∧
      reading μ 2 0 θ = b * Γ.kernel 0 θ ^ 2 := by
  obtain ⟨x,y,hx,hy,hxy,hgap⟩ :=
    h.toSampleAt.near_gap h.strict tip_ne_zero.symm (by norm_num : (0:ℝ) < 1/256)
  have hp := sq_pos_of_pos (Ring.Control.kernel_pos Γ hxy)
  have hs : 0 - (y-x) = x-y := by abel
  have hn : 0 ≠ y-x := (sub_ne_zero.mpr hxy.symm).symm
  refine ⟨y-x, reading μ 2 x y / Γ.kernel x y ^ 2, ?_,
    (div_lt_iff₀ hp).mpr hgap, ?_⟩
  · have hd := dist_sub_sub_le y x tip 0
    rw [sub_zero] at hd
    linarith only [hx,hy,hd]
  · unfold Ring.Gauge.kernel at hp
    rw [h.toSnapshot.radial 2 hn, h.toSnapshot.radial 2 hxy, Ring.Gauge.kernel, Ring.Gauge.kernel,
      hs, div_mul_cancel₀ _ hp.ne']

theorem anchor {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Δ : ℝ} {q : Cycle} (h : Selected ν S z μ Δ q) :
    ∃ (θ : Point 2) (b : ℝ), dist θ tip < 1/128 ∧ b < 2 ∧
      reading μ 2 0 θ = b * powerKernel Δ 0 θ ^ 2 :=
  anchor_at h.general

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Gap
