module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe.Table

/-! A normal exterior mass produces a bounded inner reading which respects one-site replacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe

open MeasureTheory Network Network.Flow Finset Critical
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Recovery (Exterior)
open Letter.Period.Magnetic.Initial (Tested)
open Slot (Mass ValidLocal price price_pos)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v : ℝ}
    (hA : 1 ≤ F.protect) (hu : u < 1/2) (hvu : v ≤ u) (hv : v < 1/2)
    (θ : Wide) (o : F.Tables)
open Visit (Same Respects test)
open Letter.Period.Magnetic.Initial (swap)
variable (M : Mass F u)

def reading : Mass F v →L[ℝ] ℝ :=
  (N.eval _).flip (N.average M (N.pre Prod.swap measurable_swap (pair hA hu hvu θ o)))

theorem tested : Tested (reading hA hu hvu θ o M) := ⟨_,fun _ => rfl⟩

theorem reading_eq (Y : Mass F v) : reading hA hu hvu θ o M Y =
    N.eval _ M (N.average Y (pair hA hu hvu θ o)) := by
  rw [← N.eval_product,Letter.Period.Magnetic.Initial.swap]
  rfl

include hv in
theorem respects : Respects θ o hA hv (reading hA hu hvu θ o M) := by
  intro X Y he
  rw [reading_eq,reading_eq]
  apply congrArg (N.eval _ M)
  apply Table.ext
  intro x
  rw [N.average_apply,N.average_apply,slice hA hu hvu hv θ o x]
  split_ifs with hx
  · rw [map_smul,map_smul]
    exact congrArg (_ • ·) (he x.val (exterior hx))
  rw [map_zero,map_zero]

include hv in
theorem atom {x : Slot.Local F u} (hx : Clear F v x.val) (Y : Mass F v) :
    N.eval _ (Slot.point θ x) (N.average Y (pair hA hu hvu θ o)) =
      test θ o hA hv x.val Y := by
  rw [Slot.point,map_smul,_root_.smul_apply,N.eval_dirac,N.average_apply,
    slice hA hu hvu hv θ o x,ite_eq_left hx,map_smul,smul_smul,
    mul_inv_cancel₀ (price_pos _ _ _).ne',one_smul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe
end
