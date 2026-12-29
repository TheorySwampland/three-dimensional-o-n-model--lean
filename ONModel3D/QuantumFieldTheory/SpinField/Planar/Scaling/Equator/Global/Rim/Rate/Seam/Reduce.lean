module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Rate.Seam.Limit
import Mathlib.Tactic.Linarith

/-! Recovery of the full test from bounded exterior windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Rate.Seam

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm Arm.Slot Arm.Slot.Step.Jump

variable {S : Finset Sweep.Site → ℝ} {M r q D : ℝ}

/-- A uniform bound obtained by observing only a finite part of the
exterior also pays for the entire exterior of the fixed square. -/
theorem finite (hs : StripEntropy S M) (he : ExteriorDecay S)
    (hr : 0 < r) (_hq : 0 < q) (hu : q ≤ 1)
    (h : ∀ l : ℝ, charge S (Flat.bar (r/8) (q*r)) (Flat.bottom r r)
      (Flat.room l l \ Flat.room r r) ≤ D) : G S r (r/8) (q*r) ≤ D := by
  let A := Flat.bar (r/8) (q*r)
  let J := Flat.bottom r r
  let B := Flat.top r r \ A
  let Q := Flat.room r r
  have ha : Sweep.Window A := Flat.window_bar ..
  have hj : Sweep.Window J := Flat.window_bottom ..
  have hb : Sweep.Window B := (Flat.window_top ..).sdiff ha
  have hQ : Sweep.Window Q := Flat.window_room ..
  have hsA : A ⊆ Flat.top r r := by
    rintro z ⟨hx,hy,ht⟩
    refine ⟨⟨by linarith only [hr,hx],?_⟩,hy⟩
    rw [abs_of_nonneg hy]
    exact ht.trans_le (mul_le_of_le_one_left hr.le hu)
  have hun : A ∪ B = Flat.top r r := union_sdiff_cancel hsA
  have htot : J ∪ (A ∪ B) = Q := by
    rw [hun]
    ext z
    simp only [J,Q,Flat.bottom,Flat.top,mem_union,mem_inter_iff,mem_ofPred_eq]
    grind
  have hd : Disjoint J (A ∪ B) := by
    rw [hun]
    exact disjoint_left.mpr fun z hz hy => (show z.im < 0 from hz.2).not_ge hy.2
  have hd' : Disjoint A B := disjoint_left.mpr fun _ hz hy => hy.2 hz
  have hi : A ∪ B ⊆ Flat.room r r := hun.subset.trans inter_subset_left
  have ht := (decay hs he (ha.union hb) hi).const_add D
  rw [add_zero] at ht
  refine ge_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop r] with l hl
  let P := Flat.room l l
  have hp : Sweep.Window P := Flat.window_room ..
  have hin : Q ⊆ P := fun _ hz => ⟨hz.1.trans_le hl,hz.2.trans_le hl⟩
  have hB : B ⊆ P := (subset_union_right.trans hi).trans hin
  have h₀ : P \ (A ∪ B) = J ∪ (P \ Q) := by grind
  have h₁ : P \ B = A ∪ J ∪ (P \ Q) := by grind
  have hn := hs.exterior_nonneg hb hp hB
  have hv : charge S A J (P \ Q) ≤ D := h l
  rw [charge_eq S ha hj (hp.sdiff hQ)] at hv
  change Buffer.price S A J B ≤ D + exteriorCost S (A ∪ B) P
  rw [Buffer.price,exteriorCost,h₀]
  rw [exteriorCost,h₁] at hn
  linarith only [hv,hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Rate.Seam
end
