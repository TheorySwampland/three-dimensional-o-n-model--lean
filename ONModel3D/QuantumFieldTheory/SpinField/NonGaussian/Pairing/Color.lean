module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing.Sum

/-! The Wick kernel of two uncorrelated components. Separating the two
colors factors the sum into independent pairings of the two sets of labels.
This factorization is only for the comparison kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing

open Finset

variable {ι : Type} [LinearOrder ι] (l : ι → Fin 2) (C : ι → ι → ℝ)

/-- Only a pair with identical component labels contributes. -/
def sameColor (i j : ι) : ℝ := if l i = l j then C i j else 0

private theorem color_step {s : Finset ι} {i : ι} (hi : i ∈ s)
    (hmin : ∀ j ∈ s, i ≤ j) {a b : Fin 2} (ha : l i = a) (hab : a ≠ b)
    (ih : ∀ t ⊂ s, pairSum (sameColor l C) t =
      pairSum C (t.filter fun k => l k = a) * pairSum C (t.filter fun k => l k = b)) :
    pairSum (sameColor l C) s =
      pairSum C (s.filter fun k => l k = a) * pairSum C (s.filter fun k => l k = b) := by
  have hia : i ∈ s.filter (fun k => l k = a) := mem_filter.mpr ⟨hi,ha⟩
  rw [pairSum_step _ hi hmin,
    pairSum_step C hia (fun j hj => hmin j (mem_filter.mp hj).1),
    ← filter_erase, sum_mul, sum_filter]
  refine sum_congr rfl fun j hj => ?_
  by_cases hj' : l j = a
  · have hbi : i ∉ s.filter (fun k => l k = b) := by simp [ha,hab]
    have hbj : j ∉ s.filter (fun k => l k = b) := by simp [hj',hab]
    rw [ih _ (erase_pair_ssubset hi j)]
    simp only [sameColor,ha,hj',ite_true,filter_erase,erase_eq_of_notMem hbi,
      erase_eq_of_notMem hbj,mul_assoc]
  · simp [sameColor,ha,hj',Ne.symm hj']

theorem pairSum_sameColor (s : Finset ι) :
    pairSum (sameColor l C) s =
      pairSum C (s.filter fun i => l i = 0) * pairSum C (s.filter fun i => l i = 1) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h0 | hs
    · simp [h0]
    have hi := s.min'_mem hs
    have h2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
    rcases h2 (l (s.min' hs)) with ha | ha
    · exact color_step l C hi s.min'_le ha (by decide) ih
    · rw [mul_comm]
      refine color_step l C hi s.min'_le ha (by decide) fun t ht => ?_
      rw [ih t ht,mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing
end
