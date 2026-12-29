module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Spread.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Uniform

/-! Use the whole inner box as the sampling set. For any prescribed
increase of the constants the free estimates hold uniformly, once
the ambient volume contains a fixed dilation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Spread

open StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Threshold (betaChi_pos free_at_chi)
open NonGaussian.Qualification (amplitude)
open Thermal.Length.Linear (Clear)
open Thermal.Length.Weak (level)
open Thermal.Length.Arrival (place)
open Current.Twist.Row
open Current.Twist.Row.Label.Diagonal (Local)
open Thermal.Length (in_band)


theorem free (ht : Current.BoundedTwist) :
    ∃ e > (0:ℝ), ∃ K₀ ≥ (1:ℝ), ∃ L : ℕ, ∀ K ≥ K₀, ∀ (β : Length.Band) (s : ℕ), 1 ≤ s → (s:ℝ)*m β ≤ 1 →
      ∀ N : ℕ, L*s ≤ N →
        Local (freeGraph (in_band β.property).1.le (box N)) 1 (box s) (place N 0)
          (Jump.tile (2*s) 0) K (e * Thermal.Length.Weak.level β s ^ 2) (amplitude (XY.freeState β) s) := by
  obtain ⟨α,C,_,_,hC,hR⟩ := Power.rows_of_current ht
  obtain ⟨e,he,K₀,hK,L,_,hl⟩ := Label.Diagonal.uniform (by norm_num : (0:ℝ) ≤ 3/2)
    (by norm_num) hC
  refine ⟨e, he, K₀, hK, L, fun K hk β s hs hm N hn => ?_⟩
  have hc : Clear (1 : ↥(box N) → ℝ) (0+0) (L*s) := by
    refine ⟨zero_le_one,le_rfl,fun x hx => ?_,fun _ _ => rfl⟩
    simpa only [zero_add] using Critical.Cut.box_subset hn hx
  have ht : box s ⊆ Jump.tile s 0 := by
    intro x hx
    rw [Jump.mem_tile,sub_zero]
    exact Critical.Cut.box_subset (by omega : s ≤ 3*s) hx
  have hv : (s:ℝ)^3 ≤ (box s).card := by exact_mod_cast Critical.cube_le_card_box s
  have hr := history (hR β β.property s hm) s le_rfl
  exact (hl K hk L le_rfl).1 β s hs hr N 0 0 1 hc (box s) ht hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Spread
