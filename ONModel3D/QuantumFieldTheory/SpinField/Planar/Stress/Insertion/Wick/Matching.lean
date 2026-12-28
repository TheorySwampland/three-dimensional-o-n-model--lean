module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Wick.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Ordered

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry
open Filter MeasureTheory
open scoped Topology ContDiff

open Scaling NonGaussian NonGaussian.Pairing
open QFTInfra.Field.CorrelationFunction

namespace Insertion.Wick

/-! Bound all Wick pairings by vertex weights. The expansion always removes
the least remaining index and its partner, so each edge is charged once. -/

open Finset

/-- Each vertex contributes one factor. The constant counts a possible
choice of the next partner at each step. -/
theorem weighted_pairs {ι : Type} [Fintype ι] [LinearOrder ι]
    {C : ι → ι → ℝ} {w d : ι → ℝ}
    (hc : ∀ i j, 0 ≤ C i j) (hw : ∀ i, 0 ≤ w i) (hd : ∀ i, 0 ≤ d i)
    (he : ∀ i j, i < j → w i * w j * C i j ≤ d i * d j)
    (s : Finset ι) :
    (∏ i ∈ s, w i) * pairSum C s ≤ ∏ i ∈ s, ((Fintype.card ι : ℝ) + 1) * d i := by
  let N : ℝ := (Fintype.card ι : ℝ) + 1
  have hn : 1 ≤ N := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hd' (i : ι) : 0 ≤ N * d i := mul_nonneg (zero_le_one.trans hn) (hd i)
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    let i := s.min' hs
    have hi : i ∈ s := s.min'_mem hs
    rw [pairSum_step _ hi s.min'_le, mul_sum, ← mul_prod_erase s (fun k => ((Fintype.card ι : ℝ)+1) * d k) hi]
    have hstep (j : ι) (hj : j ∈ s.erase i) :
        (∏ k ∈ s, w k) * (C i j * pairSum C ((s.erase i).erase j)) ≤
          d i * (∏ k ∈ s.erase i, N * d k) := by
      have hij : i < j := lt_of_le_of_ne (s.min'_le _ (mem_of_mem_erase hj))
        (mem_erase.mp hj).1.symm
      let t := (s.erase i).erase j
      calc
        _ = (w i * w j * C i j) * ((∏ k ∈ t, w k) * pairSum C t) := by
          rw [← mul_prod_erase s w hi, ← mul_prod_erase _ w hj]; unfold t; ring
        _ ≤ d i * d j * ∏ k ∈ t, N * d k :=
          mul_le_mul (he i j hij) (ih t (erase_pair_ssubset hi j))
            (mul_nonneg (prod_nonneg fun k _ => hw k) (pairSum_nonneg hc _))
            (mul_nonneg (hd i) (hd j))
        _ ≤ _ := by
          rw [← mul_prod_erase (s.erase i) (fun k => N * d k) hj, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (le_mul_of_one_le_left (hd j) hn) (prod_nonneg fun k _ => hd' k)) (hd i)

    refine (sum_le_sum hstep).trans ?_
    rw [sum_const, nsmul_eq_mul, ← mul_assoc]
    have hcard : ((s.erase i).card : ℝ) ≤ N :=
      (Nat.cast_le.mpr (card_le_univ _)).trans (le_add_of_nonneg_right zero_le_one)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard (hd i))
      (prod_nonneg fun k _ => hd' k)

variable {n : ℕ}

/-- A local vertex either links to the center, or to a later magnetic vertex. -/
def vertex (Δ : ℝ) (x : Point 2) (y : Config 2 n) (i : Fin n) : ℝ :=
  1 + radius (y i - x) ^ (-Δ) +
    ∑ j ∈ univ.filter (i < ·), radius (y i - y j) ^ (-2*Δ)

theorem vertex_bounds (Δ : ℝ) (x : Point 2) (y : Config 2 n) (i : Fin n) :
    1 ≤ vertex Δ x y i ∧ radius (y i - x) ^ (-Δ) ≤ vertex Δ x y i ∧
      ∀ j : Fin n, i < j → radius (y i - y j) ^ (-2*Δ) ≤ vertex Δ x y i := by
  have hp (z : Point 2) (a : ℝ) : 0 ≤ radius z ^ a := Real.rpow_nonneg (Real.sqrt_nonneg _) _
  unfold vertex
  have hsum : 0 ≤ ∑ j ∈ univ.filter (i < ·), radius (y i - y j) ^ (-2*Δ) :=
    sum_nonneg fun _ _ => hp _ _
  refine ⟨(le_add_of_nonneg_right (hp _ _)).trans (le_add_of_nonneg_right hsum),
    (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right hsum), ?_⟩
  intro j hij
  exact (single_le_sum (f := fun k => radius (y i - y k) ^ (-2*Δ))
    (fun _ _ => hp _ _) (mem_filter.mpr ⟨mem_univ j, hij⟩)).trans
    (le_add_of_nonneg_left (add_nonneg zero_le_one (hp _ _)))

end Insertion.Wick

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
