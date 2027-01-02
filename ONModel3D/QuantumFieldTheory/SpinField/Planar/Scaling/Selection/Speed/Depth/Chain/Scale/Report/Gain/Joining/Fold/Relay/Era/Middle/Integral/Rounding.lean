module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Tile.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Definition
import Mathlib.Tactic.Linarith

/-! Account for the displacement between the nearest cell of integration and the lower corner used by a magnetic word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Integral

open Critical
open QFTInfra.Foundation (Point)
open Lag.Puncture.Tile (address)
open Stress.Fixed.Construction.Mesh.Root (nearest)

theorem half_step (x : ℝ) :
    0 ≤ ⌊x+1/2⌋-⌊x⌋ ∧ ⌊x+1/2⌋-⌊x⌋ ≤ 1 := by
  refine ⟨sub_nonneg.mpr (Int.floor_mono (by linarith)),?_⟩
  have h : ⌊x+1/2⌋ ≤ ⌊x+1⌋ := Int.floor_mono (by linarith)
  rw [Int.floor_add_one] at h
  omega

theorem address_gap (d : Spacing) (z x : Point 2) :
    ‖address d.val z x - Collision.cell d (x-z)‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  rw [Pi.sub_apply,Int.norm_eq_abs,abs_le]
  simp only [address,nearest,Collision.cell,Pi.smul_apply,smul_eq_mul,
    div_eq_mul_inv ((x-z) i) d.val,mul_comm d.val⁻¹]
  have h := half_step ((x-z) i * d.val⁻¹)
  exact_mod_cast (show -1 ≤ ⌊(x-z) i*d.val⁻¹+1/2⌋ - ⌊(x-z) i*d.val⁻¹⌋ ∧
    ⌊(x-z) i*d.val⁻¹+1/2⌋ - ⌊(x-z) i*d.val⁻¹⌋ ≤ 1 from ⟨by omega,h.2⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Integral
end
