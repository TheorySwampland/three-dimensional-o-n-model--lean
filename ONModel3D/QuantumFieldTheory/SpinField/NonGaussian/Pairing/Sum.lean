module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Definition

/-! Wick sums on finite sets of labels. Removing the least label and its
partner counts every perfect pairing once, even for repeated observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing

open Finset

variable {ι : Type} [LinearOrder ι]

/-- Wick contraction of a kernel on the indicated slots. Odd orders vanish. -/
def pairSum (C : ι → ι → ℝ) (s : Finset ι) : ℝ :=
  if h : s.Nonempty then
    let i := s.min' h
    ∑ j ∈ s.erase i, C i j * pairSum C ((s.erase i).erase j)
  else 1
termination_by s.card
decreasing_by
  exact lt_of_le_of_lt card_erase_le (card_erase_lt_of_mem (s.min'_mem h))

@[simp] theorem pairSum_empty (C : ι → ι → ℝ) : pairSum C ∅ = 1 := by
  rw [pairSum, dite_eq_right Finset.not_nonempty_empty]

theorem pairSum_step (C : ι → ι → ℝ) {s : Finset ι} {i : ι}
    (hi : i ∈ s) (hmin : ∀ j ∈ s, i ≤ j) :
    pairSum C s = ∑ j ∈ s.erase i, C i j * pairSum C ((s.erase i).erase j) := by
  have h : s.Nonempty := ⟨i,hi⟩
  rw [pairSum, dite_eq_left h, (s.min'_eq_iff h i).mpr ⟨hi,hmin⟩]

theorem erase_pair_ssubset {s : Finset ι} {i : ι} (hi : i ∈ s) (j : ι) :
    (s.erase i).erase j ⊂ s :=
  Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hi)

theorem pairSum_congr {C D : ι → ι → ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, ∀ j ∈ s, C i j = D i j) : pairSum C s = pairSum D s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h0 | hs
    · simp [h0]
    let i := s.min' hs
    have hi : i ∈ s := s.min'_mem hs
    rw [pairSum_step C hi (s.min'_le),pairSum_step D hi (s.min'_le)]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hsub := erase_pair_ssubset hi j
    rw [h i hi j (mem_of_mem_erase hj), ih _ hsub (fun k hk l hl => h k (hsub.1 hk) l (hsub.1 hl))]

theorem pairSum_nonneg {C : ι → ι → ℝ} (h : ∀ i j, 0 ≤ C i j) (s : Finset ι) :
    0 ≤ pairSum C s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h0 | hs
    · simp [h0]
    have hi := s.min'_mem hs
    rw [pairSum_step C hi s.min'_le]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (h _ _) (ih _ (erase_pair_ssubset hi j))

open Filter
open scoped Topology

/-- No boundedness or positivity hypothesis is needed for passage to a limit. -/
theorem tendsto_pairSum {α : Type*} {l : Filter α} {C : α → ι → ι → ℝ} {D : ι → ι → ℝ}
    (h : ∀ i j, Tendsto (fun a => C a i j) l (𝓝 (D i j))) (s : Finset ι) :
    Tendsto (fun a => pairSum (C a) s) l (𝓝 (pairSum D s)) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h0 | hs
    · simp only [h0,pairSum_empty]
      exact tendsto_const_nhds
    have hi := s.min'_mem hs
    simp only [pairSum_step _ hi s.min'_le]
    exact tendsto_finsetSum _ fun j _ => (h _ _).mul (ih _ (erase_pair_ssubset hi j))

theorem pairSum_pair (C : ι → ι → ℝ) {i j : ι} (h : i < j) :
    pairSum C {i,j} = C i j := by
  rw [pairSum_step C (mem_insert_self i {j}) (by simp [h.le])]
  simp [h.ne]

/-- The recursive definition has exactly the convention in the question. -/
theorem pairSum_four (C : Fin 4 → Fin 4 → ℝ) : pairSum C univ = wickSum C := by
  rw [pairSum_step C (mem_univ 0) (fun j _ => Fin.zero_le j),
    show (univ : Finset (Fin 4)).erase 0 = {1,2,3} by decide,
    sum_insert (by decide : (1 : Fin 4) ∉ ({2,3} : Finset (Fin 4))),
    sum_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))), sum_singleton,
    show ({1,2,3} : Finset (Fin 4)).erase 1 = {2,3} by decide,
    show ({1,2,3} : Finset (Fin 4)).erase 2 = {1,3} by decide,
    show ({1,2,3} : Finset (Fin 4)).erase 3 = {1,2} by decide,
    pairSum_pair C (by decide : (2 : Fin 4) < 3),
    pairSum_pair C (by decide : (1 : Fin 4) < 3),
    pairSum_pair C (by decide : (1 : Fin 4) < 2), wickSum, add_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing
end
