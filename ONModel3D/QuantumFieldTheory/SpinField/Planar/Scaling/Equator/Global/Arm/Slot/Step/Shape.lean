module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Buffer
import Mathlib.Tactic.Linarith

/-! # Dyadic subdivision at both tips

The half-sized buffer is contained in the original buffer together
with the shell. The latter lies in a thin rectangle at each of the
two tangencies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

open Buffer

inductive Side where
  | west
  | east

def tip : Side → ℝ → ℝ → Set ℂ
  | .west, r, l => first r l l
  | .east, r, l => last r l l

def base : Side → ℝ → ℝ → Set ℂ
  | .west, r, l => D r ∪ left r (2*l) l
  | .east, r, l => D r ∪ right r (2*l) l

def shell (d : Side) (r l : ℝ) := tip d r l \ tip d r (l/2)

variable {d : Side}

theorem window_tip (d : Side) (r l : ℝ) : Sweep.Window (tip d r l) := by
  cases d
  · exact window_first ..
  · exact window_last ..

theorem window_base (d : Side) (r l : ℝ) : Sweep.Window (base d r l) := by
  cases d
  · exact (window_D _).union (window_left ..)
  · exact (window_D _).union (window_right ..)

theorem window_shell (d : Side) (r l : ℝ) : Sweep.Window (shell d r l) :=
  (window_tip ..).sdiff (window_tip ..)

theorem tip_mono (d : Side) (hr : 0 < r) (hl : 0 < l) : tip d r (l/2) ⊆ tip d r l := by
  have hh : l/2 ≤ l := half_le_self hl.le
  have hm := mul_le_mul_of_nonneg_right hh hr.le
  cases d with
  | west =>
    rw [tip,tip,← first_eq hr hh]
    intro z hz
    exact ⟨hz.1,fun h => hz.2 ⟨h.1,le_trans h.2 (neg_le_neg hm)⟩⟩
  | east =>
    rw [tip,tip,← last_eq hr hh]
    intro z hz
    exact ⟨hz.1,fun h => hz.2 ⟨h.1,le_trans hm h.2⟩⟩

theorem apart (d : Side) (hr : 0 < r) (hl : 0 < l) :
    Disjoint (tip d r l) (base d r l) := by
  have hh : l ≤ 2*l := by linarith only [hl]
  cases d with
  | west =>
    rw [tip,base,← first_eq hr hh]
    exact disjoint_left.mpr fun _ hx hu => hu.elim hx.1.2 hx.2
  | east =>
    rw [tip,base,← last_eq hr hh]
    exact disjoint_left.mpr fun _ hx hu => hu.elim hx.1.2 hx.2

theorem base_subset (d : Side) (hr : 0 < r) (hl : 0 < l) :
    base d r (l/2) ⊆ base d r l ∪ shell d r l := by
  have hh : l/2 ≤ l := half_le_self hl.le
  have ht : l ≤ 2*l := by linarith only [hl]
  cases d with
  | west =>
    rw [base,base,shell,tip,tip,← first_eq hr hh,show 2*(l/2) = l by ring]
    rintro z (hz|hz)
    · exact Or.inl (Or.inl hz)
    by_cases h : z.re ≤ -(l*r)
    · exact Or.inl (Or.inr ⟨front_mono hr ht hz.1,h⟩)
    exact Or.inr ⟨⟨hz.1,fun h' => h h'.2⟩,fun h' => h'.2 hz⟩
  | east =>
    rw [base,base,shell,tip,tip,← last_eq hr hh,show 2*(l/2) = l by ring]
    rintro z (hz|hz)
    · exact Or.inl (Or.inl hz)
    by_cases h : l*r ≤ z.re
    · exact Or.inl (Or.inr ⟨back_mono hr ht hz.1,h⟩)
    exact Or.inr ⟨⟨hz.1,fun h' => h h'.2⟩,fun h' => h'.2 hz⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step
end
