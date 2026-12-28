module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Door.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Door.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import Mathlib.Tactic.Linarith

/-! Both ends of the cut around the free prediction cube are at distance
between three and five times the prediction radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Door

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open MeasureTheory NonGaussian Filter
open scoped Topology

open Critical.Cut (crossing mem_crossing)
open QFTInfra.Lattice.MaximalCorrelation (translate)

def rim (s : ℕ) : Finset Site :=
  (box (5 * s)).filter fun x => 3 * (s : ℝ) ≤ ‖x‖

def cuts (s : ℕ) : Finset LatticeBond := crossing (box (4 * s))

variable {s : ℕ} {x y : Site}

theorem mem_rim : x ∈ rim s ↔ 3 * (s : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 5 * s := by
  rw [rim, Finset.mem_filter, Critical.mem_box_norm, and_comm]
  push_cast
  rfl

private theorem crossing_rim (hs : 1 ≤ s) (hx : x ∈ box (4 * s))
    (hy : y ∉ box (4 * s)) (hd : ‖x - y‖ = 1) : x ∈ rim s ∧ y ∈ rim s := by
  rw [Critical.mem_box_norm] at hx hy
  push_cast at hx hy
  have h := norm_sub_norm_le y x
  rw [norm_sub_rev, hd] at h
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  rw [mem_rim, mem_rim]
  constructor <;> constructor <;> linarith

theorem cuts_rim (hs : 1 ≤ s) (e : LatticeBond) (he : e ∈ cuts s) :
    e.1 ∈ rim s ∧ target e ∈ rim s := by
  have hd : ‖target e - e.1‖ = 1 := by
    rw [target, add_sub_cancel_left, Pi.norm_single, norm_one]
  rcases mem_crossing.mp he with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · exact crossing_rim hs hx hy ((norm_sub_rev _ _).trans hd)
  · exact (crossing_rim hs hy hx hd).symm

/-- A translated copy of the deletion around one insertion. -/
def localCut (s : ℕ) (x : Site) := push (shift_mapsBonds x) (cuts s)

def localRim (s : ℕ) (x : Site) := (rim s).image (fun y => x + y)

theorem localCut_ends (hs : 1 ≤ s) (x : Site) (e : LatticeBond) (he : e ∈ localCut s x) :
    e.1 ∈ localRim s x ∧ target e ∈ localRim s x :=
  push_endpoints (shift_mapsBonds x) (cuts_rim hs) e he

theorem localRim_le (h : y ∈ localRim s x) : ‖y - x‖ ≤ 5 * (s : ℝ) := by
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h
  rw [add_sub_cancel_left]
  exact (mem_rim.mp hz).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Door
end
