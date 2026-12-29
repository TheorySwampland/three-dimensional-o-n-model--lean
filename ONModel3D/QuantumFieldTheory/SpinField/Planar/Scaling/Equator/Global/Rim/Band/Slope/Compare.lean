module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Band.Slope.Definition
import UniqueCFT.Entropy.SweepUnfold
import Mathlib.Tactic.Linarith

/-! Comparison with an increment of ordinary mutual information. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Band

open MeasureTheory Set Filter
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot

variable {S : Finset Sweep.Site → ℝ} {E J T Y A B : Set ℂ}

private theorem grow_left (hs : Submodular S) (ha : Sweep.Window A) (hb : Sweep.Window B)
    (hy : Sweep.Window Y) (h : A ⊆ B) (hd : Disjoint B Y) :
    mutualCost S A Y ≤ mutualCost S B Y := by
  have he := mutual_left S ha hb hy
  rw [union_eq_right.mpr h] at he
  exact (le_add_of_nonneg_right (charge_nonneg hs hb hy hd)).trans_eq he.symm

/-- Bound a conditional reading by the increment of a larger test.
The remote set only needs to cover the old one up to a null set. -/
theorem bracket (hs : Submodular S) (he : Sweep.Window E) (hj : Sweep.Window J)
    (ht : Sweep.Window T) (hy : Sweep.Window Y) (ha : Sweep.Window A) (hb : Sweep.Window B)
    (hlo : A ⊆ J) (hhi : J ∪ E ⊆ B) (hd : Disjoint B Y)
    (hY : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ T → z ∈ Y) :
    charge S E J T ≤ mutualCost S B Y - mutualCost S A Y := by
  have hsub : T ∪ Y =ᵐ[volume] Y := by
    filter_upwards [hY] with z hz
    exact ⟨fun h => h.elim hz id,Or.inr⟩
  have heq : charge S E J (T ∪ Y) = charge S E J Y := by
    exact integral_congr_ae ((sites_ae_eq (ht.union hy) hy hsub).mono
      (fun ω h => congrArg (cmi S (sites ω E) (sites ω J)) h))
  have hE : Disjoint E Y := hd.mono_left (subset_union_right.trans hhi)
  have hJ : Disjoint J Y := hd.mono_left (subset_union_left.trans hhi)
  have hc := Arm.Slot.chain S he hj ht hy
  rw [heq] at hc
  have hp := charge_nonneg (H := J ∪ T) hs he hy hE
  have huv := grow_left hs ha hj hy hlo hJ
  have hub := grow_left hs (hj.union he) hb hy hhi hd
  rw [mutual_left S hj he hy] at hub
  linarith only [hc,hp,huv,hub]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Band
end
