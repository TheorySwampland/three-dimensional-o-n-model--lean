module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Length.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget.Mass.Trim
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Positivity

/-! Remove every segment with an exceptional outer exponent. Positive
segment lengths and the outer-to-inner order prevent charging the
same exponent twice, even when the list contains arbitrary gaps. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Length

open History NonGaussian NonGaussian.Budget

theorem trim {x : ℕ → ℝ} {η C c τ : ℝ} {k₀ k J N : ℕ} {L : List Segment}
    (h : Admissible x η k₀ k J N L) (hg : Budget.Growth x C)
    (hc : 0 ≤ c) (ht : 0 ≤ τ) (h₀ : 0 < k₀) (hk : 0 < k) (E : Set ℕ) :
    ∃ S : List Segment, Admissible x η k₀ k J N S ∧ (∀ s ∈ S, s.v ∉ E) ∧
      longCount S ≤ longCount L ∧ totalCost x c τ L ≤ totalCost x c τ S +
        (count E 0 (N+1) : ℝ) * ((k : ℝ) + C/2 + c) := by
  classical
  let bad := fun s : Segment => decide (s.v ∈ E)
  let S := L.filter (!bad ·)
  have hs : S.Sublist L := List.filter_sublist
  refine ⟨S,h.sublist hs,?_,(hs.filter Segment.long).length_le,?_⟩
  · intro s hmem
    simpa [bad] using (List.mem_filter.mp hmem).2
  have hd : (L.map Segment.v).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact h.ordered.imp_of_mem fun {s t} hmem _ hst =>
      (hst.1.trans_lt ((h.valid s hmem).lt h₀ hk)).ne'
  have hb : (L.map Segment.v).toFinset ⊆ Finset.Ico 0 (N+1) := by
    intro v hv
    obtain ⟨s,hs',rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    exact Finset.mem_Ico.mpr ⟨Nat.zero_le _,Nat.lt_succ_of_le (h.bounded _ hs')⟩
  have hn : (L.filter bad).length ≤ count E 0 (N+1) := by
    have hu := Finset.card_le_card (Finset.filter_subset_filter (p := (· ∈ E)) hb)
    rw [hd.card_eq_countP, List.countP_map, List.countP_eq_length_filter] at hu
    exact hu
  have hl : (L.length : ℝ) - S.length ≤ count E 0 (N+1) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (L.length_eq_length_filter_add bad).trans_le (Nat.add_le_add_right hn S.length)
  have hC := hg.nonneg
  exact (h.cost_sublist hg hc ht hs).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hl (by positivity)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Length
