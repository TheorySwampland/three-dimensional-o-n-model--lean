module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Location
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Compare
import Mathlib.Tactic.Linarith

/-! # Separating the upper and lower tangency

Both pieces may be conditioned on the same two buffers.
The two sides and the two tangencies are treated in signed
coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

open Buffer

inductive Pole where
  | north
  | south

def rise : Pole → ℂ → ℝ
  | .north, z => z.im
  | .south, z => -z.im

theorem rise_continuous (p : Pole) : Continuous (rise p) := by
  cases p
  · exact Complex.continuous_im
  · exact Complex.continuous_im.neg

theorem along_continuous (d : Side) : Continuous (along d) := by
  cases d
  · exact Complex.continuous_re.neg
  · exact Complex.continuous_re

theorem along_abs (d : Side) (z : ℂ) : |along d z| = |z.re| := by
  cases d <;> simp [along]

theorem rise_abs (p : Pole) (z : ℂ) : |rise p z| = |z.im| := by
  cases p <;> simp [rise]

def piece (d : Side) (p : Pole) (r l : ℝ) :=
  shell d r l ∩ {z | 0 < rise p z}

theorem window_piece (d : Side) (p : Pole) (r l : ℝ) : Sweep.Window (piece d p r l) :=
  ⟨(window_shell ..).measurable.inter
    (isOpen_lt continuous_const (rise_continuous p)).measurableSet,
    (window_shell ..).bounded.subset inter_subset_left⟩

variable {d : Side} {p : Pole}

theorem rise_eq (hz : z ∈ piece d p r l) : rise p z = |z.im| := by
  rw [← rise_abs p,abs_of_pos (show 0 < rise p z from hz.2)]

theorem apart_piece (d : Side) (r l : ℝ) :
    Disjoint (piece d .north r l) (piece d .south r l) := by
  refine disjoint_left.mpr fun z hx hy => ?_
  exact (not_lt_of_ge (le_of_lt (show 0 < z.im from hx.2)))
    (neg_pos.mp (show 0 < -z.im from hy.2))

theorem shell_eq (d : Side) (hr : 0 < r) (hl : 0 < l) (hu : l ≤ 1) :
    shell d r l = piece d .north r l ∪ piece d .south r l := by
  refine Subset.antisymm ?_ (union_subset inter_subset_left inter_subset_left)
  intro z hz
  have h₁ := (location hr hz).2.2
  have h₂ : l^2 * r ≤ r := mul_le_of_le_one_left hr.le (by nlinarith only [hl,hu])
  have h₃ : 0 < |z.im| := by linarith only [h₁,h₂]
  rcases ne_iff_lt_or_gt.mp (abs_pos.mp h₃) with h|h
  · exact Or.inr ⟨hz,neg_pos.mpr h⟩
  exact Or.inl ⟨hz,h⟩

def opposite (d : Side) (r l : ℝ) := outer r ∪ tip d r (l/2)

theorem window_opposite (d : Side) (r l : ℝ) : Sweep.Window (opposite d r l) :=
  (window_outer _).union (window_tip ..)

theorem away (d : Side) (hr : 0 < r) (hl : 0 < l) :
    Disjoint (base d r l) (opposite d r l) := by
  refine disjoint_union_right.mpr ⟨apart_outer ?_,
    ((apart d hr hl).mono_left (tip_mono d hr hl)).symm⟩
  cases d <;> rintro z (h|h)
  · exact h.1
  · exact h.1.1.1
  · exact h.1
  · exact h.1.1.1

theorem apart_opposite (d : Side) (r l : ℝ) :
    Disjoint (shell d r l) (opposite d r l) :=
  disjoint_union_right.mpr
    ⟨apart_outer fun _ h => (mem_shell.mp h).1,disjoint_left.mpr fun _ h => h.2⟩

def half (S : Finset Sweep.Site → ℝ) (d : Side) (p : Pole) (r l : ℝ) :=
  price S (piece d p r l) (base d r l) (opposite d r l)

theorem layer_le (hs : Submodular S) (d : Side) (hr : 0 < r) (hl : 0 < l) (hu : l ≤ 1) :
    layer S d r l ≤ half S d .north r l + half S d .south r l := by
  rw [layer,shell_eq d hr hl hu]
  refine union_le hs (window_piece ..) (window_piece ..) (window_base ..)
    (window_opposite ..) (apart_piece ..) ?_ ?_
  · rw [← shell_eq d hr hl hu]
    exact (apart d hr hl).mono_left sdiff_subset
  rw [← shell_eq d hr hl hu]
  exact apart_opposite d r l

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step
end
