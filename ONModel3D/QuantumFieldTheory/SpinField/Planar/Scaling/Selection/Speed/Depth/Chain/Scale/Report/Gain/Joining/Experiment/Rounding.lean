module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Symmetry.Probe
import Mathlib.Tactic.Linarith

/-! A radius avoiding half-integer ties makes the selected lattice digit commute with every signed spatial permutation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Critical Reference
open Selection.Network Selection.Network.Flow
open QFTInfra.Foundation (Point)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3 Space Signed site site_box point point_linear digit)
open Stress.Fixed.Construction.Mesh.Root (nearest)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Acceleration.Menu (node rounded picked)
open Selection.Network.Flow.Slot (scale)
open scoped Classical

namespace Price

variable {κ : Type} {F : Frame κ} {m j : ℕ} {r s : ℝ} {x : Point 2}

def Clear (x : Point 2) : Prop := ∀ i k, x i + 1/2 ≠ ((k : ℤ):ℝ)

private theorem neg_floor {a : ℝ} (ha : ∀ k : ℤ, a + 1/2 ≠ (k:ℝ)) :
    ⌊-a+1/2⌋ = -⌊a+1/2⌋ := by
  have hl := lt_of_le_of_ne (Int.floor_le (a+1/2)) (ha _).symm
  have hu := Int.lt_floor_add_one (a+1/2)
  rw [Int.floor_eq_iff,Int.cast_neg]
  constructor <;> linarith

theorem nearest_turn (g : Space) (hx : Clear x) :
    nearest (point g x) = site g (nearest x) := by
  funext i
  change ⌊(g⁻¹).pull Neg.neg x i+1/2⌋ = (g⁻¹).pull Neg.neg (nearest x) i
  simp only [Signed.pull,Signed.twist,nearest]
  split
  · exact neg_floor (hx _)
  rfl

theorem node_turn (g : Space) (hx : Clear ((width m:ℝ) • x)) :
    node m (point g x) = digit g m (node m x) := by
  have he : rounded m (point g x) = site g (rounded m x) := by
    unfold rounded
    rw [← nearest_turn g hx]
    exact congrArg nearest ((point_linear g).map_smul _ _).symm
  apply Subtype.ext
  change (node m (point g x)).val = site g (node m x).val
  unfold node
  split
  · rename_i h
    rw [he] at h
    rw [dite_eq_left ((site_box g _ _).mpr h)]
    exact he
  rename_i h
  rw [he] at h
  rw [dite_eq_right (mt (site_box g _ _).mp h)]
  have hz := Recovery.Letter.Restart.Symmetry.site_add g 0 0
  rw [zero_add] at hz
  exact (add_left_cancel ((add_zero _).trans hz))

theorem picked_turn (g : Space) (hx : Clear ((width m:ℝ) • ((s/r) • x))) :
    picked r s m (point g x) = digit g m (picked r s m x) := by
  exact (congrArg (node m) ((point_linear g).map_smul (s/r) x).symm).trans (node_turn g hx)

end Price
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
