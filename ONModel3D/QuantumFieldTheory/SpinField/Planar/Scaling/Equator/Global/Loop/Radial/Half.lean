module

public import UniqueCFT.Entropy.Half.Average
public import UniqueCFT.Entropy.Loop.TorquePanel
import Mathlib.Tactic.Linarith

/-! The rotating half-disk sweep is a panel with the same two tips
for its upper region and its central slit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Radial

open Filter MeasureTheory Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Half

theorem half_frame {L : ℝ} (hl : 0 < L) :
    Panel.Frame 32 L (sector L) (square L) (chamber L) := by
  refine ⟨window_sector L,window_square L,window_chamber L,inter_subset_left,square_chamber L,
    upper L,slit L,sector_upper L,inter_subset_left,sdiff_subset,
    Set.disjoint_left.mpr (fun _ hu hv => hv.2 (Or.inl hu)),
    ⟨Half.tips L,tips_count L,?_⟩,⟨Half.tips L,tips_count L,?_⟩⟩
  · intro z hz
    obtain ⟨t,ht,ha,hb⟩ := near_tip hz.1
    refine ⟨t,ht,by linarith only [ha,hl],fun w hw => ?_⟩
    have hu : margin L z ≤ 2 * line z := hz.2
    have hv := positive_margin hz.1
    have hw' : w ∉ chamber L ∨ w ∈ lower L := by
      rcases hw with ⟨hs,hx⟩ | hc
      · right
        by_contra hn
        exact hx (Or.inr ⟨hs,fun hu => hu.elim (fun he => hx (Or.inl he)) hn⟩)
      · exact Or.inl hc
    rw [abs_of_pos (by linarith only [hu,hv] : 0 < line z)] at hb
    linarith only [hu,hb,upper_far hz hw',norm_nonneg (z-w)]
  · intro z hz
    obtain ⟨t,ht,ha,hb⟩ := near_tip hz.1
    refine ⟨t,ht,by linarith only [ha,hl],fun w hw => ?_⟩
    have hp : 2 * line z < margin L z :=
      lt_of_not_ge fun h => hz.2 (Or.inl ⟨hz.1,h⟩)
    have hq : -2 * line z < margin L z :=
      lt_of_not_ge fun h => hz.2 (Or.inr ⟨hz.1,h⟩)
    have hc : |line z| ≤ margin L z / 2 := abs_le.mpr ⟨by linarith,by linarith⟩
    linarith only [hc,hb,slit_far hz hw,norm_nonneg (z-w)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Radial
