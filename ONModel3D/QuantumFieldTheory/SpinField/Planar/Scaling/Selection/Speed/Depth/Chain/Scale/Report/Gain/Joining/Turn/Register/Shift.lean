module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register.Move

/-! Translate a fine marking by one parent lattice displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw

open Finset
open Precision.Count (Connected)
open Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos)
open Acceleration
open Acceleration.Register (Packet support size span region)
open scoped Classical

variable {X Y Z : Finset Site} {x y z : Site} {H r u δ : ℝ} {m k n : ℕ}
    {D E : Finset (Finset Site)}

variable {p t : Marked}


theorem image_shift (z : Site) (X : Finset Site) :
    X.image (Equiv.addLeft z) = Register.shift z X := by
  ext y
  rw [mem_image,Register.mem_shift]
  rfl

abbrev translate (m : ℕ) (z : Site) := Equiv.addLeft (width m • z)

theorem carry_move (m : ℕ) (z : Site) (D : Finset (Finset Site)) :
    carry (translate m z) D = Register.move m z D :=
  image_congr fun X _ => image_shift _ X

theorem packet_move (m : ℕ) (z : Site) :
    Packet H (Register.move m z D) ↔ Packet H D := by
  refine ⟨fun h => ?_,fun h => h.move m z⟩
  have ht := h.move m (-z)
  rwa [Register.move_cancel] at ht

theorem fiber_shift (m : ℕ) (H : ℝ) (z y : Site) (s : ℕ) :
    fiber m H (z+y) s = (fiber m H y s).image (relabel (translate m z)) := by
  exact fiber_image (f := translate m z) (g := Equiv.addLeft z) (m := m) (H := H)
    (Register.parent_shift m z) (fun D => by rw [carry_move,packet_move])
    (fun X => by rw [image_shift,Register.connected_shift]) y s

def recast (e : D = E) (v : Mark D) : Mark E := e ▸ v

private theorem pack_cast (e : D = E) (v : Mark D) :
    (⟨D,v⟩ : Marked) = ⟨E,recast e v⟩ := by
  subst E
  rfl

def slide (m : ℕ) (z : Site) (v : Mark D) : Mark (Register.move m z D) :=
  recast (carry_move m z D) (transport (translate m z) v)

theorem relabel_slide (m : ℕ) (z : Site) (v : Mark D) :
    relabel (translate m z) ⟨D,v⟩ = ⟨Register.move m z D,slide m z v⟩ :=
  pack_cast (carry_move m z D) (transport (translate m z) v)

theorem output_slide (m : ℕ) (z : Site) (v : Mark D) :
    output m (slide m z v) = Register.shift z (output m v) := by
  have h := congrArg (fun p : Marked => output m p.2) (relabel_slide m z v)
  change output m (transport (translate m z) v) = output m (slide m z v) at h
  rw [← h,output_image (m := m) (f := translate m z) (g := Equiv.addLeft z) (Register.parent_shift m z),image_shift]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
