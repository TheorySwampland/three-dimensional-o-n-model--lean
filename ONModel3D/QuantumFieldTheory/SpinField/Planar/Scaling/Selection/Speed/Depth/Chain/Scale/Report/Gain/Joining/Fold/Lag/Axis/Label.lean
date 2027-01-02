module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Terminal.Parent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Entry
import Mathlib.Tactic.FieldSimp

/-! The exact lattice mesh, individual axis units and the real volume at each relay level agree with the frame of the measured lag. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Axis

open Finset Network Critical Reference
open Network.Flow.Mark (Book)
open Relay
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {κ : Type} (F : Flow.Frame κ)

def scale (i j : ℕ) : Spacing :=
  ⟨(mesh F i j).val⁻¹,inv_pos.mpr (mesh F i j).property⟩

theorem mesh_scale (i j : ℕ) : Layout.mesh (scale F i j) = mesh F i j := by
  apply Subtype.ext
  simp only [Layout.mesh,scale,inv_inv]

theorem volume_scale (i j : ℕ) : volume F i j = (scale F i j).val ^ 3 := rfl

theorem spread (i j n : ℕ) :
    Layout.level F.ratio (scale F (i+n*F.long) j) n = scale F i j := by
  apply Subtype.ext
  change (F.period ^ F.long)^n * (F.period^(i+n*F.long)/F.period^j)⁻¹ =
    (F.period^i/F.period^j)⁻¹
  rw [inv_div,inv_div,pow_add,Nat.mul_comm n F.long,pow_mul]
  field_simp [F.period_pos.ne']

theorem parent {m : ℕ} (he : F.period = width m) (i j : ℕ) :
    Relay.Restore.Terminal.parent m (scale F i (j+1)) = scale F i j := by
  apply Subtype.ext
  change (F.period^i/F.period^(j+1))⁻¹ / width m = (F.period^i/F.period^j)⁻¹
  rw [← he,pow_succ,inv_div,inv_div,div_right_comm,mul_div_cancel_right₀ _ F.period_pos.ne']

def list (τ r : Spacing) (a : Flow.Pattern) :=
  List.ofFn fun u : Fin a.size => Layout.mark 0 τ r (a.point u) (a.color u)

theorem measured (i j : ℕ) (k : Fin F.ends.count) :
    list F.ends.unit (scale F i j) (F.ends.outer k) = marks F i j k := by
  simp only [list,marks,Layout.mark,Layout.point,zero_add,mesh_scale,Layout.height]
  simp only [scale,div_eq_mul_inv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Axis
end
