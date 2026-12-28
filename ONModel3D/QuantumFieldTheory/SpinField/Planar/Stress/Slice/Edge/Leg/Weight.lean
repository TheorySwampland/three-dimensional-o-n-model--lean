module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Edge.Leg.Pairing

/-!
# A two-term estimate for a pair of distinguished endpoints

Once their direct contraction has been isolated, the endpoint cost in
each of the remaining matchings is completely absorbed by the spectator
weights.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open scoped Topology

namespace Slice.Leg
open Pairing Finset

variable {a H p : ℝ} {n : ℕ}

def count (n : ℕ) (H : ℝ) : ℝ := ((n : ℝ) + 1) ^ n * (H+1)^n

theorem count_pos (n : ℕ) (hH : 0 ≤ H) : 0 < count n H := by
  unfold count
  positivity

private theorem weighted {C D : Fin n → Fin n → ℝ} {X : Config 2 n}
    (ha : 0 ≤ a) (hH : 0 ≤ H) (hc : ∀ i j, 0 ≤ C i j)
    (hb : ∀ i j, i < j → a * a * C i j ≤ H * (1 + ‖X i - X j‖ ^ (-p)))
    (d : Fin n → ℝ) (hd : ∀ i, 1 ≤ d i)
    (he : ∀ i j, D i j = 0 ∨ (D i j = C i j ∧
      (i < j → ‖X i - X j‖ ^ (-p) ≤ d i * d j))) :
    a ^ n * pairSum D univ ≤ count n H * ∏ i, d i := by
  have hn (i j) : 0 ≤ D i j := by
    rcases he i j with hz | ⟨he', _⟩
    · exact hz.ge
    · exact (hc i j).trans_eq he'.symm
  have hd' (i) : 0 ≤ (H+1)*d i :=
    mul_nonneg (by positivity) (zero_le_one.trans (hd i))
  have hD (i j : Fin n) (hij : i < j) :
      a * a * D i j ≤ (H+1)*d i * ((H+1)*d j) := by
    rcases he i j with hz | ⟨he', hle⟩
    · rw [hz, mul_zero]
      exact mul_nonneg (hd' i) (hd' j)
    rw [he']
    have hdij := one_le_mul_of_one_le_of_one_le (hd i) (hd j)
    calc
      _ ≤ H * (1 + ‖X i - X j‖ ^ (-p)) := hb i j hij
      _ ≤ H * (d i * d j + d i * d j) :=
        mul_le_mul_of_nonneg_left (add_le_add hdij (hle hij)) hH
      _ = (2*H) * (d i * d j) := by ring
      _ ≤ (H+1)^2 * (d i * d j) := mul_le_mul_of_nonneg_right
        (by nlinarith [sq_nonneg H]) (zero_le_one.trans hdij)
      _ = _ := by ring
  simpa only [count, prod_mul_distrib, Fin.prod_const, Fintype.card_fin, mul_assoc] using
    Insertion.Wick.weighted_pairs hn (fun _ => ha) hd' hD univ

/-- The direct contraction contributes no spectator singularity depending
on the center. No ordering on the continuum locations is assumed. -/
theorem pairSum_bound (v x : Point 2) (y : Config 2 n)
    {C : Fin (n+2) → Fin (n+2) → ℝ}
    (ha : 0 ≤ a) (hH : 0 ≤ H) (hc : ∀ i j, 0 ≤ C i j)
    (hb : ∀ i j, i < j → a * a * C i j ≤ H *
      (1 + ‖Insertion.pairConfig v (x,y) i - Insertion.pairConfig v (x,y) j‖ ^ (-p))) :
    a ^ (n+2) * pairSum C univ ≤ count (n+2) H *
      ((∏ i, twoVertex p v x y i) + (1 + ‖v + v‖ ^ (-p)) * tailWeight p y) := by
  let b := (0 : Fin (n+1)).succ
  have hl : a ^ (n+2) * pairSum (across 0 b C) univ ≤
      count (n+2) H * ∏ i, loose p v x y i := by
    apply weighted ha hH hc hb _ (loose_one_le p v x y)
    intro i j
    unfold across
    split
    · exact .inl rfl
    · exact .inr ⟨rfl, fun hij => loose_edge p v x y i j hij (by assumption)⟩
  have ht : a ^ (n+2) * pairSum (direct 0 b C) univ ≤
      count (n+2) H * ∏ i, tight p v y i := by
    apply weighted ha hH hc hb _ (tight_one_le p v y)
    intro i j
    unfold direct
    split
    · next hi =>
      split
      · next hj => exact .inr ⟨rfl, fun hij => tight_edge p v x y i j hij (.inl ⟨hi,hj⟩)⟩
      · exact .inl rfl
    · next hi =>
      split
      · exact .inl rfl
      · next hi' => exact .inr ⟨rfl, fun hij => tight_edge p v x y i j hij (.inr ⟨hi,hi'⟩)⟩
  rw [pairSum_split C (mem_univ 0) (fun j _ => Fin.zero_le j) b, mul_add, mul_add]
  simpa only [loose, tight, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, one_mul,
    tailWeight] using add_le_add hl ht

end Slice.Leg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid
end
