module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Align.Correspondence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Round
import Mathlib.Tactic.FieldSimp

/-! Undo a period dilation before rounding the new and old
templates on the common mesh. The integer shift between the two
origins is independent of the letter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Align

open Critical Network
open Network.Flow (Frame)
open Network.Flow.Mark (Leg Book resizeLeg)
open QFTInfra.Foundation (Point)
open Reconcile.Shift (move)
open Limb (lattice tied)
open scoped Classical

variable {κ : Type} {F : Frame κ} {j j' : ℕ} {i : ℤ}

theorem mesh (F : Frame κ) (hi : (j':ℤ) = j+i) :
    (Signal.step F j).val = F.period^i * (Signal.step F j').val := by
  change (F.period^j)⁻¹ = F.period^i * (F.period^j')⁻¹
  rw [← zpow_natCast,← zpow_natCast,hi,zpow_add₀ F.period_pos.ne',
    mul_inv_rev,← mul_assoc,mul_inv_cancel₀ (zpow_pos F.period_pos _).ne',one_mul]

theorem scaled (F : Frame κ) (hi : (j':ℤ) = j+i) (x : Point 2) (a : Leg) :
    lattice (Signal.step F j') x a =
      lattice (Signal.step F j) (F.period^i • x)
        (resizeLeg (Flow.step F.period F.period_pos i) a) := by
  let r := F.period^i
  have h (v : ℝ) : (r*v)/(Signal.step F j).val = v/(Signal.step F j').val := by
    rw [mesh F hi]
    dsimp only [r]
    field_simp [(zpow_pos F.period_pos i).ne',(Signal.step F j').property.ne']
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · change Collision.cell _ (a.1-x) = Collision.cell _ (r • a.1-r • x)
    rw [← smul_sub]
    funext k
    change ⌊(a.1-x) k / (Signal.step F j').val⌋ = ⌊(r*(a.1-x) k)/(Signal.step F j).val⌋
    rw [h]
  exact congrArg (fun z : ℝ => ⌊z⌋₊) (h a.2.1.val).symm

theorem offset (d : Spacing) (x z₀ : Point 2) (a : Leg) :
    ‖(lattice d x a).1 - (Collision.cell d (z₀-x) + (lattice d z₀ a).1)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => ?_
  change ‖⌊(a.1 k-x k)/d.val⌋ - (⌊(z₀ k-x k)/d.val⌋ + ⌊(a.1 k-z₀ k)/d.val⌋)‖ ≤ 1
  rw [Int.norm_eq_abs]
  have h := Int.floor_add_eq_or ((z₀ k-x k)/d.val) ((a.1 k-z₀ k)/d.val)
  rw [← add_div,add_comm (z₀ k-x k),sub_add_sub_cancel] at h
  have ha : |⌊(a.1 k-x k)/d.val⌋ - (⌊(z₀ k-x k)/d.val⌋ + ⌊(a.1 k-z₀ k)/d.val⌋)| ≤ (1:ℤ) := by
    rw [abs_le]
    omega
  exact_mod_cast ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Align
end
