module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.End.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Tail.Markov
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin

/-! A common exponential moment of the four endpoint counts in every
free volume containing the annulus, uniformly up to criticality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.End

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction.WallGate
open Stress.Fixed.Gap.Arm (BondState)
open Stress.Fixed.Gap.Arm.Band (count ends record)
open Stress.Fixed.Gap.Arm.Tail
open Rewire (probability probability_nonneg)
open Classical

variable {Ω : Finset Site} {β σ C K T : ℝ} {d u s L : ℕ}

private theorem side (hβ : 0 ≤ β) (hle : β ≤ NonGaussian.betaChi)
    (hT : 1 ≤ T) (hσ : 0 < σ) (hC : 0 ≤ C) (hp : Thin.PowerOne σ C K)
    (hd : 1 ≤ d) (hk : K ≤ d) (hprice : C * ((1:ℝ) / d) ^ σ ≤ 1 / (4 * T))
    (hs : 2 * (u+1) ≤ s) (hr : 2 * d ≤ s) (hl : 16 * s ≤ L)
    (ha : annulus u L ⊆ Ω) (i : Fin 2) (b : Bool) :
    (∑ ω : BondState (annulus u L), T ^ (ends s L (record s L ω) i b).card *
      probability β (XY.freeLaw β Ω) ω) ≤ Stage.patchCost d := by
  cases b
  · refine moment hβ hle (near_good (by omega : 1 ≤ s) hl ha i) hT hσ hC hp hd hk hprice
      (by omega : d ≤ s / 2) ?_ ?_ _ (fun ω => near_active hs hl ω i)
    · exact fun _ hx => Angle.box_le_box (by omega : s ≤ 64 * (s / 2)) (Finset.mem_sdiff.mp hx).1
    · intro x hx y hy
      rcases Finset.mem_union.mp hy with h | h
      · exact wall_gap hx h (.inr (by omega))
      · exact wall_gap hx h (.inl (by omega))
  · refine moment hβ hle (far_good hs hl ha i) hT hσ hC hp hd hk hprice
      (by omega : d ≤ L / 16) ?_ ?_ _ (fun ω => far_active hs hl ω i)
    · exact fun _ hx => Angle.box_le_box (by omega : 3 * L / 4 ≤ 64 * (L / 16))
        (Finset.mem_sdiff.mp hx).1
    · intro x hx y hy
      rcases Finset.mem_union.mp hy with h | h
      · exact wall_gap hx h (.inr (by omega))
      · exact wall_gap hx h (.inl (by omega))

theorem uniform (ht : Current.BoundedTwist) :
    ∃ M > (0:ℝ), ∃ d : ℕ, ∀ β : ℝ, 0 ≤ β → β ≤ NonGaussian.betaChi →
      ∀ u s L : ℕ, 2 * (u+1) ≤ s → 2 * d ≤ s → 16 * s ≤ L →
      ∀ Ω : Finset Site, Rewire.annulus u L ⊆ Ω →
        (∑ ω : BondState (Rewire.annulus u L), (512:ℝ) ^ count s L (record s L ω) *
          probability β (XY.freeLaw β Ω) ω) ≤ M := by
  obtain ⟨σ,C,K,hσ,hC,_,hp,_⟩ := Thin.power ht
  have hs : 0 < σ := by linarith
  have hT : (1:ℝ) ≤ (512:ℝ)^4 := by norm_num
  obtain ⟨d,hd,hk,hprice⟩ := Stage.choose_divisor hs C K (zero_lt_one.trans_le hT)
  refine ⟨4 * Stage.patchCost d, mul_pos (by norm_num) (Stage.patchCost_pos d), d,
    fun β hβ hle u s L hu hr hl Ω ha => ?_⟩
  exact four_moment (fun ω : BondState (annulus u L) => fun i b =>
    (ends s L (record s L ω) i b).card) _ (probability_nonneg hβ _)
    (by norm_num : (1:ℝ) ≤ 512)
    (side hβ hle hT hs hC.le hp hd hk hprice hu hr hl ha)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.End
end
