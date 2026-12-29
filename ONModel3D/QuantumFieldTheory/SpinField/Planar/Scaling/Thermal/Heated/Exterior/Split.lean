module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Compare

/-! A positive label can terminate at an ordinary partner or
reach the common exterior point. In the latter case the partner
also pays one arm. The remaining moment retains every other label. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior

open NonGaussian Bridge Bridge.Sector

variable {I E : Type} [DecidableEq I] [Fintype I] [Fintype E]
    (g : Graph I E) (o : I) (p n : I → ℕ) {Q : I → ℝ}

theorem split (hQ : 0 ≤ Q) (hQ' : Q ≤ 1) (B : I → ℝ) (hB : 0 ≤ B)
    (h : ∀ b, n b ≠ 0 → ∀ q : I → ℝ, 0 ≤ q → q ≤ Q →
      residual g (hold o 1 q) p (n - Pi.single b 1) ≤
        residual g (hold o 0 q) p (n - Pi.single b 1) + B b) (a : I) :
    residual g (hold o 1 Q) (p + Pi.single a 1) n ≤
      residual g (hold o 0 Q) (p + Pi.single a 1) n +
        ∑ b, (n b : ℝ) * (B b * response g 1 a b +
          residual g 1 p (n - Pi.single b 1) * (response g 1 a o * response g 1 o b)) := by
  let c := ∑ b, (n b : ℝ) * residual g 1 p (n - Pi.single b 1) * response g 1 o b
  let w := fun i => (n i : ℝ) * B i + if i = o then c else 0
  have ho : residual g 1 (p + Pi.single o 1) n ≤ c := residual_extract g zero_le_one p n o
  have hc := (residual_nonneg _ _ _ _).trans ho
  have hw : 0 ≤ w := fun i => add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hB i))
    (ite_nonneg hc le_rfl)
  have hw' : residual g 1 (p + Pi.single o 1) n ≤ w o := by
    simp only [w]
    exact ho.trans (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (hB o)))
  have ht (q) (hq : 0 ≤ q) (hq' : q ≤ Q) (i) (hi : i ≠ o) :
      terminal g (hold o 1 q) p n i ≤ terminal g (hold o 0 q) p n i + w i := by
    simp only [terminal,w,ite_eq_right hi,add_zero,← mul_add]
    by_cases hn : n i = 0
    · simp [hn]
    exact mul_le_mul_of_nonneg_left (h i hn q hq hq') (Nat.cast_nonneg _)
  refine (compare g o p n w hQ hQ' hw hw' ht a).trans (add_le_add le_rfl ?_)
  refine (Finset.sum_le_sum (s := Finset.univ) fun b _ =>
    mul_le_mul_of_nonneg_left (response_mono g (hold_le o hQ' le_rfl) a b) (hw b)).trans_eq ?_
  simp only [w,add_mul,ite_mul,zero_mul,Finset.sum_add_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,ite_eq_left]
  unfold c
  rw [Finset.sum_mul,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior
