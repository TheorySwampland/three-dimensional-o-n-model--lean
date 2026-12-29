module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Limit.Bin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Count.Limit
import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Rim
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Unit.Rectangle.Corner
import Mathlib.Tactic.Linarith

/-! The zero layer outside the rounded lattice cube lies in the
physical open exterior used to pass the predicted row to its limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return

open Critical Filter QFTInfra.Foundation
open Recovery (location)
open Recovery.Block.Placement (outside)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped Topology

def holeCenter (a : Spacing) (x : Point 2) : Site := fun j => ⌊x j/a.val⌋

theorem holeCenter_plane (a : Spacing) {x : Point 2} (hx : x 0 = 0) :
    holeCenter a x 0 = 0 := by
  simp [holeCenter,hx]

def holeRecord (a r : Spacing) (x : Point 2) : Set Site :=
  {y | y 0 = 0 ∧ y ∉ move (holeCenter a x) (box ⌊r.val/a.val⌋₊)}

theorem record_eq_inter (a r : Spacing) (x : Point 2) (Λ : Finset Site) :
    (record (holeCenter a x) ⌊r.val/a.val⌋₊ Λ : Set Site) = (Λ : Set Site) ∩ holeRecord a r x := by
  classical
  ext y
  simp only [record,holeRecord,Finset.mem_coe,Finset.mem_filter,Set.mem_inter_iff,Set.mem_ofPred_eq]

theorem holeRecord_face (a r : Spacing) (x : Point 2) :
    holeRecord a r x ⊆ Stiffness.Markov.level 0 0 :=
  fun _ hy => hy.1

theorem holeRecord_exterior {a r : Spacing} (hsmall : a.val ≤ r.val/2) (x : Point 2) :
    holeRecord a r x ⊆ location a ⁻¹' outside (fun j => x j-r.val/2) (fun j => x j+r.val/2) := by
  intro y hy
  change ∃ j, location a y j < x j-r.val/2 ∨ x j+r.val/2 < location a y j
  by_contra! h
  apply hy.2
  apply Stiffness.Geometry.mem_move_box.mpr
  intro j
  have hc : |location a (holeCenter a x) j - x j| ≤ a.val :=
    (Recovery.Block.Unit.control a x x j).2.2.2
  have hy' : |location a y j - x j| ≤ r.val/2 := by
    rw [abs_le]
    constructor <;> linarith only [(h j).1,(h j).2]
  have hdist : |location a y j - location a (holeCenter a x) j| ≤ r.val :=
    (abs_sub_le (location a y j) (x j) (location a (holeCenter a x) j)).trans (by
      rw [abs_sub_comm (x j)]
      linarith only [hc,hy',hsmall])
  change |a.val*(y j:ℝ)-a.val*(holeCenter a x j:ℝ)| ≤ r.val at hdist
  rw [← mul_sub,abs_mul,abs_of_pos a.property] at hdist
  have hd := (le_div_iff₀' a.property).mpr hdist
  rw [Int.natCast_floor_eq_floor (div_nonneg r.property.le a.property.le),Int.le_floor]
  push_cast
  exact hd

theorem eventually_holeRecord_exterior {a : ℕ → Spacing} (ha : Vanishing a)
    (r : Spacing) (x : Point 2) :
    ∀ᶠ n in atTop, holeRecord (a n) r x ⊆ location (a n) ⁻¹'
      outside (fun j => x j-r.val/2) (fun j => x j+r.val/2) :=
  (ha.eventually_le_const (half_pos r.property)).mono fun _ hn => holeRecord_exterior hn x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return
end
