module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing.Sum

/-! An upper envelope for distinct pairs controls every Wick
contraction. The normalization occurs once per vertex. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Reading

open Finset NonGaussian.Pairing

theorem wick_cover {ι : Type} [LinearOrder ι] {A D : ι → ι → ℝ} {r : ℝ}
    (h : ∀ i j, i ≠ j → 0 ≤ A i j ∧ A i j ≤ r ^ 2 * D i j) (s : Finset ι) :
    0 ≤ pairSum A s ∧ pairSum A s ≤ r ^ s.card * pairSum D s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    let i := s.min' hs
    have hi : i ∈ s := s.min'_mem hs
    have hmin : ∀ j ∈ s, i ≤ j := s.min'_le
    rw [pairSum_step A hi hmin,pairSum_step D hi hmin,mul_sum]
    constructor
    · exact sum_nonneg fun j hj => mul_nonneg (h i j (mem_erase.mp hj).1.symm).1
        (ih _ (erase_pair_ssubset hi j)).1
    refine sum_le_sum fun j hj => ?_
    obtain ⟨ha,hb⟩ := h i j (mem_erase.mp hj).1.symm
    obtain ⟨hc,hd⟩ := ih _ (erase_pair_ssubset hi j)
    refine (mul_le_mul hb hd hc (ha.trans hb)).trans_eq ?_
    have he : 2 + ((s.erase i).erase j).card = s.card := by
      have hh := card_pos.mpr (show (s.erase i).Nonempty from ⟨j,hj⟩)
      rw [card_erase_of_mem hi] at hh
      rw [card_erase_of_mem hj,card_erase_of_mem hi]
      omega
    rw [mul_mul_mul_comm,← pow_add,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Reading
