module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Band.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Window
import Mathlib.Tactic.Linarith

/-! The chain rule reads the added wedges from the fixed wall toward the tip. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Band

open Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot

variable {S : Finset Sweep.Site → ℝ} {r q W H x y B : ℝ}

private theorem panel_zero (W H : ℝ) : panel W H 0 = wall W (1/128) H := by
  refine Set.Subset.antisymm ?_ (fun z hz => Or.inr ⟨hz,hz.1.le⟩)
  rintro z (hz | hz)
  · exact ⟨hz.1,hz.2.1,hz.2.2.1,hz.2.2.2.trans_le
      (mul_le_mul_of_nonneg_right (by norm_num) hz.1.le)⟩
  exact hz.1

private theorem panel_end (W H : ℝ) : panel W H W = wall W (-(1/128)) H := by
  refine Set.Subset.antisymm ?_ subset_union_left
  rintro z (hz | hz)
  · exact hz
  exact ((not_le.mpr hz.1.2.1) hz.2).elim

private theorem step (S : Finset Sweep.Site → ℝ) (r q W H : ℝ) (hxy : x ≤ y) :
    mutualCost S (panel W H x) (far r q) - mutualCost S (panel W H y) (far r q) =
      charge S (panel W H x \ panel W H y) (panel W H y) (far r q) := by
  have he : panel W H y ⊆ panel W H x := by
    rintro z (hz | hz)
    · exact Or.inl hz
    exact Or.inr ⟨hz.1,hxy.trans hz.2⟩
  have hh := mutual_left S (window_panel W H y)
    ((window_panel W H x).sdiff (window_panel W H y)) (window_far r q)
  rw [union_sdiff_cancel he] at hh
  rw [hh,add_sub_cancel_left]

theorem bound (hr : 0 < r) (hW : r ≤ W) (h5 : W ≤ 5*r) (hq : 0 < q)
    (hu : q ≤ 1/8000) (hB : 0 ≤ B)
    (h₁ : charge S (panel W H (W/2) \ panel W H W) (panel W H W) (far r q) ≤ B)
    (h₂ : ∀ s : ℝ, 0 < s → s ≤ W/4 →
      charge S (panel W H s \ panel W H (2*s)) (panel W H (2*s)) (far r q) ≤ B)
    (h₃ : ∀ s : ℝ, 0 < s → s ≤ q^2*r/8 →
      charge S (panel W H 0 \ panel W H s) (panel W H s) (far r q) ≤ B) :
    flank S r q W (1/128) H - flank S r q W (-(1/128)) H ≤ 100*(1+|Real.log q|)*B := by
  rw [flank,flank,← panel_zero,← panel_end]
  refine price (f := fun x => mutualCost S (panel W H x) (far r q)) hr hW h5 hq hu hB ?_ ?_ ?_
  · rwa [step S r q W H (by linarith : W/2 ≤ W)]
  · intro s hs hs'
    rw [step S r q W H (by linarith : s ≤ 2*s)]
    exact h₂ s hs hs'
  · intro s hs hs'
    rw [step S r q W H hs.le]
    exact h₃ s hs hs'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Band
end
