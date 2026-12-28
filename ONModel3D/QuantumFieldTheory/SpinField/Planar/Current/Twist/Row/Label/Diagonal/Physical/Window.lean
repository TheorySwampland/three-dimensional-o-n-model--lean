module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Volume.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Tile
import Mathlib.Tactic.Abel

/-! A single pool of separated ordinary legs contains the
translated annulus and at least three quarters of the actual sampling
set, including when the mark lies on its boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Scaling.Thermal Scaling.Thermal.Length
open Jump (tile mem_tile)
open Critical (mem_box_norm)

variable {s t L : ℕ} {z i x u : Site} {D : Finset Site}

def wide (s t : ℕ) (z i : Site) :=
  (tile (2*t) z).filter fun u => (s:ℝ)/2 ≤ dist i u

theorem enlarge_tile (hi : i ∈ tile t z) : i ∈ tile (2*t) z :=
  mem_tile.mpr (Critical.Cut.box_subset (by omega) (mem_tile.mp hi))

theorem coverage (hs : 0 < s) (ht : 16*s ≤ t) (hd : D ⊆ tile t z)
    (hn : (t:ℝ)^3 ≤ D.card) (i : Site) :
    ∃ F ⊆ D, F ⊆ wide s t z i ∧ 3 * (D.card:ℝ) ≤ 4 * F.card := by
  let p (u : Site) := (s:ℝ)/2 ≤ dist i u
  have he : (D.filter fun u => ¬ p u).card ≤ (box s).card := by
    refine Finset.card_le_card_of_injOn (fun u => u-i) ?_
      (fun _ _ _ _ h => sub_left_inj.mp h)
    intro u hu
    have h : dist i u < (s:ℝ)/2 := not_le.mp (Finset.mem_filter.mp hu).2
    change u-i ∈ box s
    rw [mem_box_norm, ← dist_eq_norm, dist_comm]
    exact h.le.trans (half_le_self (Nat.cast_nonneg _))
  have hc : 4 * (box s).card ≤ D.card := by
    have hh := Nat.pow_le_pow_left (show 2 * (2*s+1) ≤ t by omega) 3
    have hd' : t^3 ≤ D.card := by exact_mod_cast hn
    rw [Pressure.box_card]
    rw [mul_pow] at hh
    omega
  refine ⟨D.filter p, Finset.filter_subset _ _, ?_, ?_⟩
  · intro u hu
    obtain ⟨hu,h⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨enlarge_tile (hd hu),h⟩
  · have hh := Finset.card_filter_add_card_filter_not (s := D) p
    exact_mod_cast (show 3 * D.card ≤ 4 * (D.filter p).card by omega)

theorem shift_wide (ht : 16*s ≤ t) (hi : i ∈ tile t z) (hx : x ∈ box (s/4))
    (hu : u ∈ shell s) : i-x+u ∈ wide s t z i := by
  have h₁ := mem_box_norm.mp (mem_tile.mp hi)
  have h₂ := mem_box_norm.mp (Finset.mem_sdiff.mp hu).1
  have h₃ : 16*(s:ℝ) ≤ t := by exact_mod_cast ht
  rw [wide, Finset.mem_filter, mem_tile, mem_box_norm]
  constructor
  · rw [show i-x+u-z = (i-z) + (u-x) by abel]
    refine (norm_add_le ..).trans ?_
    push_cast at h₁ h₂ ⊢
    linarith only [h₁,h₂,h₃,small_norm hx,norm_sub_le u x,Nat.cast_nonneg (α := ℝ) s]
  · rw [dist_eq_norm,show i-(i-x+u) = x-u by abel, ← dist_eq_norm]
    exact shell_far hx hu

theorem shift_room {R : ℕ} (hL : L + 4 ≤ R) (ht : s ≤ t) (hi : i ∈ tile t z)
    (hx : x ∈ box (s/4)) :
    ‖i-z-x‖ + (↑(L*s:ℕ):ℝ) ≤ (↑(R*t:ℕ):ℝ) := by
  have h₁ := mem_box_norm.mp (mem_tile.mp hi)
  have h₂ : (s:ℝ) ≤ t := Nat.cast_le.mpr ht
  have h₃ : (↑(L*s:ℕ):ℝ) + 4*t ≤ (↑(R*t:ℕ):ℝ) := by
    have he := Nat.mul_le_mul_right t hL
    rw [Nat.add_mul] at he
    exact_mod_cast (Nat.add_le_add_right (Nat.mul_le_mul_left L ht) (4*t)).trans he
  push_cast at h₁
  linarith only [h₁,h₂,h₃,small_norm hx,norm_sub_le (i-z) x,Nat.cast_nonneg (α := ℝ) t]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal
end
