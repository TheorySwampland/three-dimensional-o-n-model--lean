module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Contraction

/-! # Controlling a Wick pairing sum by its weighted rows -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Buffer

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry Filter MeasureTheory
open scoped Topology InnerProductSpace

open Finset NonGaussian.Pairing

/-- The number of potential partners is absorbed into the row sum,
instead of contributing a factorial to the norm bound. -/
theorem pair_bound {ι : Type} [Fintype ι] [LinearOrder ι]
    {C : ι → ι → ℝ} {w : ι → ℝ} {L : ℝ}
    (hL : 1 ≤ L) (hc : ∀ i j, 0 ≤ C i j) (hw : ∀ i, 0 ≤ w i)
    (hr : ∀ i, (∑ j, w i * w j * C i j) ≤ L) (s : Finset ι) :
    (∏ i ∈ s, w i) * pairSum C s ≤ ∏ _ ∈ s, L := by
  have hl := zero_le_one.trans hL
  have hp (i j) := mul_nonneg (mul_nonneg (hw i) (hw j)) (hc i j)
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    let i := s.min' hs
    have hi : i ∈ s := s.min'_mem hs
    rw [pairSum_step _ hi s.min'_le, mul_sum, ← mul_prod_erase s (fun _ => L) hi]
    have hu : (∑ j ∈ s.erase i, w i * w j * C i j) ≤ L :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => hp i j).trans (hr i)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hu (prod_nonneg fun _ _ => hl))
    rw [sum_mul]
    refine sum_le_sum fun j hj => ?_
    let t := (s.erase i).erase j
    calc
      _ = (w i * w j * C i j) * ((∏ k ∈ t, w k) * pairSum C t) := by
        rw [← mul_prod_erase s w hi, ← mul_prod_erase _ w hj]
        unfold t
        ring
      _ ≤ (w i * w j * C i j) * ∏ _ ∈ t, L :=
        mul_le_mul_of_nonneg_left (ih t (erase_pair_ssubset hi j)) (hp i j)
      _ ≤ _ := by
        rw [← mul_prod_erase (s.erase i) (fun _ => L) hj]
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left
          (prod_nonneg fun _ _ => hl) hL) (hp i j)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Buffer
end
