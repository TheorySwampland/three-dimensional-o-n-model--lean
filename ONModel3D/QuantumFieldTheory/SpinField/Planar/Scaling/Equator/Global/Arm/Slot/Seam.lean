module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Information
import Mathlib.Tactic.Linarith

/-! # Cost of opening a slot in a conditioning region

Either sign of the mixed difference is controlled by the information
between the removed part and both wings, given the retained part. This
estimate applies to the directly sampled entropy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot

open MeasureTheory Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

variable {X Y H Z : Set ℂ}

theorem remove (hs : Submodular S) (hx : Sweep.Window X) (hh : Sweep.Window H)
    (hy : Sweep.Window Y) (hz : Sweep.Window Z) (hd : Disjoint Z (X ∪ Y)) :
    |charge S X (H ∪ Z) Y - charge S X H Y| ≤ charge S Z H (X ∪ Y) := by
  have h₁ := chain S hx hh hy hz
  have h₂ := chain S hx hh hz hy
  have h₃ := chain S hz hh hy hx
  have h₄ := chain S hz hh hx hy
  rw [union_comm Z Y] at h₂
  rw [charge_symm S X (H ∪ Y) Z] at h₁
  rw [charge_symm S X H Z] at h₂
  rw [union_comm Y X] at h₃
  have hd₁ := hd.mono_right (subset_union_left (t := Y))
  have hd₂ := hd.mono_right (subset_union_right (s := X))
  refine abs_le.mpr ⟨?_,?_⟩
  · linarith only [h₁,h₂,h₄,charge_nonneg (H := H ∪ Y) hs hz hx hd₁,
      charge_nonneg (H := H ∪ X) hs hz hy hd₂]
  linarith only [h₁,h₂,h₃,charge_nonneg (H := H) hs hz hy hd₂,
    charge_nonneg (H := H) hs hz hx hd₁]

def keep (r ε : ℝ) := K r ε ∪ L r ε

def seam (r ε : ℝ) := D r \ keep r ε

theorem window_keep (r ε : ℝ) : Sweep.Window (keep r ε) := (window_K ..).union (window_L ..)

theorem window_seam (r ε : ℝ) : Sweep.Window (seam r ε) := (window_D _).sdiff (window_keep ..)

theorem mem_seam : z ∈ seam r ε ↔ z ∈ D r ∧ -(ε*r) < z.re ∧ z.re < ε*r := by
  constructor
  · intro h
    refine ⟨h.1,lt_of_not_ge fun h₁ => h.2 (Or.inl ⟨h.1,h₁⟩),
      lt_of_not_ge fun h₂ => h.2 (Or.inr ⟨h.1,h₂⟩)⟩
  rintro ⟨h,h₁,h₂⟩
  exact ⟨h,fun hz => hz.elim (fun h' => h₁.not_ge h'.2) (fun h' => h₂.not_ge h'.2)⟩

theorem keep_seam (r ε : ℝ) : keep r ε ∪ seam r ε = D r := by
  have h : keep r ε ⊆ D r := union_subset inter_subset_left inter_subset_left
  ext z
  exact ⟨fun hz => hz.elim (fun h' => h h') (fun h' => h'.1),fun hz =>
    (em (z ∈ keep r ε)).elim Or.inl (fun h' => Or.inr ⟨hz,h'⟩)⟩

theorem seam_disjoint (r v w l ε : ℝ) : Disjoint (seam r ε) (left r v l ∪ right r w l) :=
  Set.disjoint_left.mpr fun _ hx hy =>
    hy.elim (fun h => h.1.2 hx.1) (fun h => h.1.2 hx.1)

theorem seam_distance {x y : ℂ} (hx : x ∈ seam r ε) (hy : y ∈ left r v l ∪ right r w l) :
    (l-ε)*r < dist x y := by
  obtain ⟨_,h₁,h₂⟩ := mem_seam.mp hx
  rcases hy with h|h
  · have h₃ : y.re ≤ -(l*r) := h.2
    rw [dist_eq_norm]
    refine lt_of_lt_of_le ?_ (Complex.re_le_norm (x-y))
    rw [Complex.sub_re]
    linarith only [h₁,h₃]
  have h₃ : l*r ≤ y.re := h.2
  rw [dist_comm,dist_eq_norm]
  refine lt_of_lt_of_le ?_ (Complex.re_le_norm (y-x))
  rw [Complex.sub_re]
  linarith only [h₂,h₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot
end
