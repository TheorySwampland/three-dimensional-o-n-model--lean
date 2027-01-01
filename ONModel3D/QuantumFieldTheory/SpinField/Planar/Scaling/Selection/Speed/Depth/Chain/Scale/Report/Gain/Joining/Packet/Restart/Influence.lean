module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Bound
import Mathlib.Tactic.Linarith

/-! Read the strict squared influence estimate from the smallness
bound on the selected channel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Restart

open Critical Filter Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Restart.Tagged.Omit (Influence)

variable {A : Type} [Fintype A] {m : ℕ} {K : Channel (width m) A}

theorem small_influence (h : Letter.Packet.Field.Small K) :
    ∃ κ ≥ (0:ℝ), (width m:ℝ)^3 * κ^2 < 1 ∧ Influence K κ := by
  obtain ⟨κ,hκ,hb,hi⟩ := h
  refine ⟨κ,hκ,?_,hi⟩
  have he : (width m:ℝ)^3 = ((width m:ℝ)^(3/2:ℝ))^2 := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  rw [he,← mul_pow]
  have hu : (width m:ℝ)^(3/2:ℝ) * κ < 1 := by linarith only [hb]
  exact (sq_lt_one_iff_abs_lt_one _).mpr (by rwa [abs_of_nonneg (by positivity)])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Restart
end
