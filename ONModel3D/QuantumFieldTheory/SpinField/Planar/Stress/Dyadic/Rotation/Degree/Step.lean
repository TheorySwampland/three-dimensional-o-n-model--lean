module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Degree.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Degree.Variance

/-! # Charging the mixed variance to the two pure differences -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Degree

def Safe (n : ℕ) (a c : Field) (z : Node) : Prop :=
  ∀ w ∈ square z (4 * 2^n), |a w| ≤ 1 ∧ |c w| ≤ 1

theorem score_safe {n : ℕ} {m a c : Field} (b : Field) (z : Node)
    (ha : diff (dx n) m = diff (dy n) a) (hc : diff (dy n) m = diff (dx n) c)
    (h : Safe n a c z) :
    score (blend (dx n) (dy n) m) (blend (dx n) (dy n) b) z ≤
      blend (dx n) (dy n) (score m b) z + 392 *
        (mix (dx n) (mix (dy n) (mix (dy n) (gap (dy n) a))) z +
          mix (dx n) (mix (dx n) (mix (dy n) (gap (dx n) c))) z) := by
  have hn : 0 < (2:ℕ)^n := by positivity
  refine (score_blend (dx n) (dy n) m b z).trans_eq ?_
  refine congrArg (fun x => blend (dx n) (dy n) (score m b) z + 392*x) ?_
  apply congrArg₂ (· + ·)
  · apply mix_congr <;> apply mix_congr <;> apply mix_congr <;>
      apply variance_eq_gap ha <;> exact (h _ (by simp only [mem_square, dx, dy, Prod.fst_add, Prod.snd_add]; omega)).1
  · apply mix_congr <;> apply mix_congr <;> apply mix_congr <;>
      apply variance_eq_gap hc <;> exact (h _ (by simp only [mem_square, dx, dy, Prod.fst_add, Prod.snd_add]; omega)).2

open Finset

theorem sum_three_le (f : Field) (hf : ∀ w, 0 ≤ f w)
    (z : Node) (d e u : Axis) (n : ℕ) (hd : Small d) (he : Small e) (hu : Small u)
    {m l : ℕ} (hl : m + 3*2^n ≤ l) :
    ∑ w ∈ square z m, mix (d n) (mix (e n) (mix (u n) f)) w ≤ ∑ w ∈ square z l, f w := by
  have ha := hd n
  have hb := he n
  have hc := hu n
  have h₁ := mix_nonneg hf (u n)
  have h₂ := mix_nonneg h₁ (e n)
  exact (sum_mix_le _ h₂ z (d n) (l := m+2^n) (by omega) (by omega)).trans
    ((sum_mix_le _ h₁ z (e n) (l := m+2*2^n) (by omega) (by omega)).trans
      (sum_mix_le _ hf z (u n) (by omega) (by omega)))

theorem score_zero {m b : Field} {z : Node} (hb : b z = 1) : score m b z = 0 := by
  refine max_eq_left ?_
  rw [hb]
  nlinarith only [sq_nonneg (m z)]

theorem sum_step (n : ℕ) (m a c b : Field) (z : Node) {l k : ℕ}
    (ha : diff (dx n) m = diff (dy n) a) (hc : diff (dy n) m = diff (dx n) c)
    (hs : ∀ w ∈ square z l, Safe n a c w ∨ blend (dx n) (dy n) b w = 1)
    (hk : l+3*2^n ≤ k) :
    (∑ w ∈ square z l, score (blend (dx n) (dy n) m) (blend (dx n) (dy n) b) w) ≤
      (∑ w ∈ square z (l+4*2^n), score m b w) +
      392 * ((∑ w ∈ square z k, gap (dy n) a w) + ∑ w ∈ square z k, gap (dx n) c w) := by
  have hm := sum_blend_le _ (score_nonneg m b) z n (m := l) (l := l+4*2^n) le_rfl
  have hu := sum_three_le _ (gap_nonneg (dy n) a) z dx dy dy n small_dx small_dy small_dy hk
  have hv := sum_three_le _ (gap_nonneg (dx n) c) z dx dx dy n small_dx small_dx small_dy hk
  refine le_trans ?_ (add_le_add hm (mul_le_mul_of_nonneg_left (add_le_add hu hv)
    (by norm_num : (0:ℝ) ≤ 392)))
  rw [← sum_add_distrib, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro w hw
  rcases hs w hw with h | h
  · exact score_safe b w ha hc h
  · rw [score_zero h]
    have h₁ := mix_nonneg (mix_nonneg (mix_nonneg (gap_nonneg (dy n) a) (dy n))
      (dy n)) (dx n) w
    have h₂ := mix_nonneg (mix_nonneg (mix_nonneg (gap_nonneg (dx n) c) (dy n))
      (dx n)) (dx n) w
    exact add_nonneg (blend_nonneg (score_nonneg m b) _ _ _)
      (mul_nonneg (by norm_num) (add_nonneg h₁ h₂))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Degree
end
