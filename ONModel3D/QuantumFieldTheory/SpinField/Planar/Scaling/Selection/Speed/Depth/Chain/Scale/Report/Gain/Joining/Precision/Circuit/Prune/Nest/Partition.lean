module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest.Root
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The children have disjoint label sets. Their available powers multiply without a loss depending on the number of roots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest

open Finset
open Network.Diagram (radius_triangle radius_distance_comm)
open scoped Classical

local notation "ρ" => QFTInfra.Foundation.radius (d := 2)

variable {ι : Type} {a : ι → Ring} {S T : Finset ι} {t : ℝ} {i j k : ι}

theorem branch_center (ht : 1 ≤ t) (h : k ∈ branch t a S i) :
    ρ ((a k).pos-(a i).pos) ≤ (a i).hole := by
  rcases (mem_filter.mp h).2 with rfl|h
  · rw [← Network.Volume.dist_center, dist_self]
    exact (Ring.hole_pos _).le
  exact h.close ht (self_mem (a k).live.le _)

theorem Separated.partition (h : Separated t a S) (ht : 1 ≤ t) :
    (roots t a S : Set ι).PairwiseDisjoint (branch t a S) := by
  intro i hi j hj hij
  have hu := h.apart ht hi hj hij
  rw [Ring.Apart] at hu
  refine disjoint_left.mpr fun k hki hkj => ?_
  have hv := radius_triangle (a i).pos (a k).pos (a j).pos
  rw [radius_distance_comm (a i).pos (a k).pos] at hv
  linarith only [hu,hv,branch_center ht hki,branch_center ht hkj,
    Ring.radius_order ht (a i),Ring.radius_order ht (a j)]

theorem Separated.multiply (h : Separated t a S) (ht : 1 ≤ t) {E : Type*} [CommMonoid E]
    (X : ι → E) :
    (∏ i : ↥(roots t a S), ∏ j ∈ branch t a S i.val, X j) = ∏ j ∈ S, X j := by
  rw [Finset.prod_coe_sort _ (fun i => ∏ j ∈ branch t a S i, X j),← Finset.prod_biUnion (h.partition ht),roots_cover ht]

theorem Separated.count (h : Separated t a S) (ht : 1 ≤ t) :
    (∑ i : ↥(roots t a S), (branch t a S i.val).card) = S.card := by
  rw [Finset.sum_coe_sort _ (fun i => (branch t a S i).card),← Finset.card_biUnion (h.partition ht),roots_cover ht]

theorem Separated.pay (h : Separated t a S) (ht : 1 ≤ t) (u : ℝ) {C : ℝ} (hc : 0 < C) :
    C^Fintype.card ↥(roots t a S) *
      (∏ i : ↥(roots t a S), u^(branch t a S i.val).card / C) = u^S.card := by
  rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,
    Finset.prod_pow_eq_pow_sum,h.count ht,mul_div_cancel₀ _ (pow_pos hc _).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest
end
