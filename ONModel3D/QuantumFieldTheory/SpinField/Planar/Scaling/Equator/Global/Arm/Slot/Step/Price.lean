module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Shape
import Mathlib.Tactic.Linarith

/-! # The two costs of one dyadic split

Each shell inherits the inner buffer on one side and the
union of the outer buffer and the smaller tip on the other.
Submodularity replaces the inner buffer of the smaller tip. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

open Buffer

theorem split (S : Finset Sweep.Site → ℝ) {X Y : Set ℂ} (h : Y ⊆ X) (H G : Set ℂ) :
    price S X H G = price S (X \ Y) H (G ∪ Y) + price S Y (H ∪ (X \ Y)) G := by
  unfold price
  rw [show (X \ Y) ∪ (G ∪ Y) = X ∪ G by grind,
    show Y ∪ (H ∪ (X \ Y)) = X ∪ H by grind,
    union_comm H (X \ Y),union_comm Y G]
  ring

def layer (S : Finset Sweep.Site → ℝ) (d : Side) (r l : ℝ) :=
  price S (shell d r l) (base d r l) (outer r ∪ tip d r (l/2))

def cost (S : Finset Sweep.Site → ℝ) (d : Side) (r l : ℝ) :=
  price S (tip d r l) (base d r l) (outer r)

theorem cost_le (hs : Submodular S) (d : Side) (hr : 0 < r) (hl : 0 < l) :
    cost S d r l ≤ layer S d r l + cost S d r (l/2) := by
  have hh := tip_mono d hr hl
  have hd : Disjoint (tip d r (l/2)) (base d r l ∪ shell d r l) :=
    disjoint_union_right.mpr ⟨(apart d hr hl).mono_left hh,
      disjoint_left.mpr fun _ hx hy => hy.2 hx⟩
  have he := forward hs (window_tip ..) (window_base ..)
    ((window_base ..).union (window_shell ..)) (base_subset d hr hl) hd
  rw [cost,cost,split S hh]
  exact add_le_add le_rfl (add_le_add he le_rfl)

def pair (S : Finset Sweep.Site → ℝ) (r l : ℝ) :=
  layer S .west r l + layer S .east r l

def total (S : Finset Sweep.Site → ℝ) (r l : ℝ) :=
  west S r l + east S r l

theorem total_le (hs : Submodular S) (hr : 0 < r) (hl : 0 < l) :
    total S r l ≤ pair S r l + total S r (l/2) := by
  change cost S .west r l + cost S .east r l ≤ pair S r l +
    (cost S .west r (l/2) + cost S .east r (l/2))
  unfold pair
  linarith only [cost_le hs .west hr hl,cost_le hs .east hr hl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step
end
