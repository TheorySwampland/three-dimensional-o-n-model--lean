module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Height.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Cover.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Cut
import Mathlib.Tactic.Linarith

/-! One local problem for each center and each subset of previously
disclosed centers. The bounding wall fits in the sevenfold cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Height

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian Scaling.Equator.Window
open Ramp (Panel)
open Ramp.Shell (InBand Middle Motion)
open Stress.Fixed.Construction.Mesh.Height.Minimum (volume_cube mem_cube)
open Stress.Fixed.Construction.Mesh.Root.Block
open scoped ENNReal Classical

variable {m n r : ℕ} {L : ℝ} {T : Finset Site}

variable {c : Site}

theorem inside {a b : ℕ} (h : a ≤ b) : move c (box a) ⊆ move c (box b) :=
  map_subset_map.mpr ((monotone_nat_of_le_succ PhaseDiagram.Pressure.box_succ) h)

theorem disjoint (c : Site) (r : ℕ) :
    Disjoint (move c (box r)) (Screen.wall c r) :=
  disjoint_left.mpr fun _ hx hy =>
    (mem_sdiff.mp hy).2 (inside (show r ≤ 2*r by omega) hx)

theorem above (c : Site) (r : ℕ) :
    Disjoint (Screen.wall c r) (move c (box ⌊(8:ℝ) / 5 * r⌋₊)) := by
  have h : ⌊(8:ℝ) / 5 * r⌋₊ ≤ 2*r := Nat.floor_le_of_le (by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) r])
  exact disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 (inside h hy)

theorem local_wall (c : Site) (hr : 0 < r) :
    Screen.wall c r ⊆ move c (box (7*r)) :=
  sdiff_subset.trans ((Ramp.neighbor_ball _ _).trans (inside (by omega)))

theorem resamples (c : Site) (hr : 0 < r) :
    ResamplesWindow betaChi (move c (box (7*r))) (Screen.localLaw c r) := by
  have he : neighborhood (move c (box (7*r))) ⊆ move c (box (20*r)) :=
    (Ramp.neighbor_ball _ _).trans (inside (by omega))
  intro F
  exact integral_resample_of_interior betaChi he 0 PhaseDiagram.XY.aligned (observe F)

abbrev Choice (T : Finset Site) := ↥T × ↥T.powerset

theorem choice_bound (hc : T.card ≤ m) : Fintype.card (Choice T) ≤ m * 2 ^ m := by
  unfold Choice
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, card_powerset]
  exact Nat.mul_le_mul hc (Nat.pow_le_pow_right (by decide) hc)

/-- Evaluate the information for this cube after disclosing exactly the
chosen subset of earlier cubes. -/
def score (ν : Ramp.Channel.State) (r : ℕ) (L : ℝ) (k : Choice T) (p : Heights T n) :=
  ENNReal.ofReal (Screen.cost (Screen.localLaw k.1.val r) (boxSum ν r) k.1.val r
    (Screen.region k.2.val r ∩ move k.1.val (box (2*r)))
    (Screen.clip (panel r L p) (move k.1.val (box (2*r)))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Height
end
