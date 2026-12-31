module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Band

/-! The protected geometry makes the bands of all items disjoint. A legal family therefore loses at most one mark per item in this grading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

open QFTInfra.Foundation (Point radius)
open Finset
open scoped Classical

variable {A B : ℝ} {x y : Item} {w : Family}

theorem last_lt_first (hA : 1 ≤ A) (hB : 1 < B) (h : Within A B x y) :
    x.last B < y.first := by
  have hn := Mobius.radius_nonneg (x.center - y.center)
  have hm := le_mul_of_one_le_left (x.last_pos hB.le).le hA
  exact ((hm.trans (le_add_of_nonneg_left hn)).trans_lt h).trans_le (y.hole_le hA)

theorem separate (hA : 1 ≤ A) (hB : 1 < B) (h : Free A B x y) :
    Disjoint (band B x) (band B y) := by
  refine disjoint_left.mpr fun z hx hy => ?_
  obtain ⟨h₁,h₂,h₃⟩ := mem_band.mp hx
  obtain ⟨h₄,h₅,h₆⟩ := mem_band.mp hy
  rcases h with h|h|h
  · have hz : radius (0 : Point 2) = 0 := by simp [radius]
    rw [Apart,h₁,h₄,sub_self,hz] at h
    exact h.not_ge (add_nonneg (mul_nonneg (zero_le_one.trans hA) (x.last_pos hB.le).le)
      (mul_nonneg (zero_le_one.trans hA) (y.last_pos hB.le).le))
  · exact h₃.not_ge ((level_mono hB (x.last_pos hB.le) (last_lt_first hA hB h).le).trans h₅)
  exact h₆.not_ge ((level_mono hB (y.last_pos hB.le) (last_lt_first hA hB h).le).trans h₂)

theorem amount_eq (hA : 1 ≤ A) (hB : 1 < B) (h : Legal A B w.2) :
    amount B w = total w := by
  rw [amount,bins,card_biUnion (fun _ _ _ _ hij => separate hA hB (h hij))]
  exact sum_congr rfl fun i _ => card_band hB _

theorem count_le (w : Family) : count w.2 ≤ total w + w.1 := by
  have hh : (∑ _ : Fin w.1, (1:ℕ)) = w.1 := by simp
  refine le_trans ?_ (le_of_eq (congrArg (total w + ·) hh))
  rw [total,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  cases w.2 i with
  | inl _ => exact Nat.zero_le _
  | inr _ => exact le_rfl

theorem bins_join (B : ℝ) (w v : Family) : bins B (join w v) = bins B w ∪ bins B v := by
  ext z
  rw [mem_bins,mem_union,mem_bins,mem_bins]
  constructor
  · rintro ⟨i,hi⟩
    cases i using Fin.addCases with
    | left i => exact Or.inl ⟨i,by simpa only [join,Fin.append_left] using hi⟩
    | right i => exact Or.inr ⟨i,by simpa only [join,Fin.append_right] using hi⟩
  rintro (⟨i,hi⟩|⟨i,hi⟩)
  · exact ⟨Fin.castAdd v.1 i,by simpa only [join,Fin.append_left] using hi⟩
  exact ⟨Fin.natAdd w.1 i,by simpa only [join,Fin.append_right] using hi⟩

theorem join_left (B : ℝ) (w v : Family) : amount B w ≤ amount B (join w v) := by
  rw [amount,amount,bins_join]
  exact card_le_card subset_union_left

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
