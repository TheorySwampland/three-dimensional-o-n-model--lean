module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Peak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Block

/-! Counting ordinary growth records in an interval ending at an
approximate record of a strictly larger slope. The last few indices can
be dropped without requiring that the new endpoint is a record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Series

open NonGaussian.Budget
open IntegerCharge.Growth.History (peak peak_le_iff le_peak count sum_count)

variable {x : ℕ → ℝ} {p α C M : ℝ} {a b n : ℕ}

def indices (x : ℕ → ℝ) (p : ℝ) := {i | IsRecord x p i}

private theorem step (h : Growth x C) (hp : 0 ≤ p) (j : ℕ) :
    peak (fun i => x i - p * i) (j+1) ≤ peak (fun i => x i - p * i) j +
      (2 + C) * count (indices x p) (j+1) (j+1+1) := by
  classical
  let f := fun i => x i - p * i
  have hC := h.nonneg
  have hcost : 0 ≤ (2 + C) * count (indices x p) (j+1) (j+1+1) := by positivity
  refine peak_le_iff.mpr fun i hi => ?_
  rcases hi.eq_or_lt with rfl | hlt
  · by_cases hr : IsRecord x p (j+1)
    · have hcard : count (indices x p) (j+1) (j+1+1) = 1 := by
        have he : j+1 ∈ indices x p := hr
        simp [count,Finset.filter_singleton,he]
      rw [hcard,Nat.cast_one,mul_one]
      have ht := h (i := j) (j := j+1) (by omega)
      have hb : x j - p * j ≤ peak f j := le_peak f le_rfl
      change x (j+1) - p * (↑(j+1 : ℕ) : ℝ) ≤ peak f j + (2 + C)
      push_cast at ht ⊢
      linarith only [ht,hb,hp]
    · unfold IsRecord at hr
      push Not at hr
      obtain ⟨k,hk,hh⟩ := hr
      have hk' : k ≤ j := by
        have : k ≠ j+1 := by rintro rfl; exact lt_irrefl _ hh
        omega
      exact hh.le.trans ((le_peak f hk').trans (le_add_of_nonneg_right hcost))
  · exact (le_peak f (show i ≤ j by omega)).trans (le_add_of_nonneg_right hcost)

private theorem cost (h : Growth x C) (hp : 0 ≤ p) (han : a ≤ n) :
    peak (fun i => x i - p * i) n ≤ peak (fun i => x i - p * i) a +
      (2 + C) * count (indices x p) (a+1) (n+1) := by
  induction n, han using Nat.le_induction with
  | base => simp [count]
  | succ j hj ih =>
    refine (step h hp j).trans ?_
    rw [← sum_count (indices x p) (Nat.succ_le_succ hj) (Nat.le_succ (j+1)),
      Nat.cast_add, mul_add, ← add_assoc]
    exact add_le_add ih le_rfl

theorem count_lower (h : Growth x C) (hp : 0 ≤ p) (hα : 0 < α)
    (hh : ∀ i ≤ n, x i - (p+α) * i ≤ x n - (p+α) * n + M)
    (hab : a ≤ b) (hbn : b ≤ n) :
    α * ((n:ℝ)-a) - M ≤
      (2+C) * ((count (indices x p) (a+1) (b+1) : ℝ) + ((n:ℝ)-b)) := by
  classical
  have han := hab.trans hbn
  let f := fun i => x i - p * i
  have hb : peak f a ≤ x n - (p+α) * n + M + α * a := by
    refine peak_le_iff.mpr fun i hi => ?_
    unfold f
    linarith only [hh i (hi.trans han),
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi) hα.le]
  have hlo : x n - p * n ≤ peak f n := le_peak f le_rfl
  have hi := cost h hp han
  rw [← sum_count (indices x p) (Nat.succ_le_succ hab) (Nat.succ_le_succ hbn),Nat.cast_add] at hi
  have hl : (count (indices x p) (b+1) (n+1) : ℝ) ≤ (n:ℝ) - b := by
    rw [← Nat.cast_sub hbn]
    apply Nat.cast_le.mpr
    unfold count
    exact (Finset.card_filter_le _ _).trans_eq (by rw [Nat.card_Ico]; omega)
  have hC := h.nonneg
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl hl) (by positivity))
  dsimp only [f] at hlo hb
  linarith only [hlo,hb,hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Series
