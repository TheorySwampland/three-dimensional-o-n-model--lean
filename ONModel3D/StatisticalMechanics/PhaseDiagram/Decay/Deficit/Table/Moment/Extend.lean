module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment.Sample
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment.Extrapolation

/-! The mean tensor without weight from the weighted ones, and its crude bound,
non-gaussianity/positive/polynomial.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment

open Finset

open MeasureTheory

variable {S α β : Type} [MeasurableSpace S] [Fintype α] [Fintype β]
  (ν : Measure S) [IsProbabilityMeasure ν] {u : S → α → ℝ} {F : S → β → ℝ}

/-- The extrapolation of the weighted tensors to the weight one. -/
theorem tensor_extrapolate (hu : ∀ a, Bounded fun s => u s a) (hF : ∀ k, Bounded fun s => F s k)
    {D : S → ℝ} (hD : Bounded D) {M : ℕ} {w : ℕ → ℝ}
    (hw : ∀ a : ℕ → ℝ, ∑ l ∈ range (M + 1), w l * ∑ b ∈ range (M + 1), a b * (1 + (l:ℝ) / M) ^ b = a 0)
    (T : ℝ) (c : ℕ) :
    tensor ν u F (fun _ => 1) c ≤ (∑ l ∈ range (M + 1), |w l|) * ∑ l ∈ range (M + 1), |w l| *
      tensor ν u F (fun s => partialExp M (T * (1 + (l:ℝ) / M) * D s)) c := by
  have one (v : Fin c → α) (k : β) : entry ν u F (fun _ => 1) c v k = ∑ l ∈ range (M + 1), w l *
      entry ν u F (fun s => partialExp M (T * (1 + (l:ℝ) / M) * D s)) c v k := by
    let f : S → ℝ := fun s => (∏ i, dev ν u s (v i)) * F s k
    have hf : Bounded f := (Bounded.prod _ fun i => dev_bounded hu (v i)).mul (hF k)
    refine Eq.trans ?_ ((hw fun b : ℕ => T ^ b / b.factorial * ∫ s, f s * D s ^ b ∂ν).symm.trans
      (sum_congr rfl fun l _ => congrArg _ ?_))
    · simp [entry, f]
    have e (s : S) : (∏ i, dev ν u s (v i)) * F s k * partialExp M (T * (1 + (l:ℝ) / M) * D s) =
        ∑ b ∈ range (M + 1), T ^ b / b.factorial * (1 + (l:ℝ) / M) ^ b * (f s * D s ^ b) := by
      rw [partialExp, mul_sum]
      exact sum_congr rfl fun b _ => by simp only [f, mul_pow]; ring
    simp only [entry]
    simp_rw [e]
    rw [integral_finsetSum _ fun b _ => ((hf.mul (hD.pow b)).const_mul _).integrable _]
    exact sum_congr rfl fun b _ => by rw [integral_const_mul]; ring
  have point (v : Fin c → α) (k : β) : entry ν u F (fun _ => 1) c v k ^ 2 ≤
      (∑ l ∈ range (M + 1), |w l|) * ∑ l ∈ range (M + 1), |w l| *
        entry ν u F (fun s => partialExp M (T * (1 + (l:ℝ) / M) * D s)) c v k ^ 2 := by
    rw [one]
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => abs_nonneg _)
      (fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)) fun l _ => le_of_eq ?_
    rw [mul_pow, ← sq_abs (w l)]; ring
  unfold tensor
  refine (sum_le_sum fun v _ => sum_le_sum fun k _ => point v k).trans (le_of_eq ?_)
  simp_rw [← mul_sum]
  congr 1
  simp_rw [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun v _ => sum_comm

theorem sq_integral_le {f : S → ℝ} (hf : Bounded f) : (∫ s, f s ∂ν) ^ 2 ≤ ∫ s, f s ^ 2 ∂ν := by
  have := pow_integral_le hf.abs (fun _ => abs_nonneg _) ν 2
  simp_rw [sq_abs] at this
  refine le_trans ?_ this
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) abs_integral_le_integral_abs 2

/-- The crude bound of the mean tensor by the lengths. -/
theorem tensor_one_le (hu : ∀ a, Bounded fun s => u s a) (hF : ∀ k, Bounded fun s => F s k)
    (c : ℕ) : tensor ν u F (fun _ => 1) c ≤
      ∫ s, (∑ a, dev ν u s a ^ 2) ^ c * ∑ k, F s k ^ 2 ∂ν := by
  have b (v : Fin c → α) (k : β) := entry_bounded (ν := ν) hu hF (Bounded.const (X := S) 1) v k
  have e (s : S) : (∑ a, dev ν u s a ^ 2) ^ c * ∑ k, F s k ^ 2 =
      ∑ v : Fin c → α, ∑ k, ((∏ i, dev ν u s (v i)) * F s k * 1) ^ 2 := by
    rw [Fintype.sum_pow, sum_mul_sum]
    refine sum_congr rfl fun v _ => sum_congr rfl fun k _ => ?_
    rw [mul_one, mul_pow, prod_pow]
  simp_rw [e]
  rw [integral_finsetSum _ fun v _ => (Bounded.sum _ fun k => (b v k).pow 2).integrable _]
  refine sum_le_sum fun v _ => ?_
  rw [integral_finsetSum _ fun k _ => ((b v k).pow 2).integrable _]
  exact sum_le_sum fun k _ => sq_integral_le ν (b v k)

/-- Moments of the length of the centred vector. -/
theorem integral_dev_pow_le (hu : ∀ a, Bounded fun s => u s a) (q : ℕ) :
    ∫ s, (∑ a, dev ν u s a ^ 2) ^ q ∂ν ≤ 4 ^ q * (2 * ∫ s, (∑ a, u s a ^ 2) ^ q ∂ν) := by
  let n : S → ℝ := fun s => ∑ a, u s a ^ 2
  have hn : Bounded n := Bounded.sum _ fun a => (hu a).pow 2
  have n0 (s) : 0 ≤ n s := sum_nonneg fun _ _ => sq_nonneg _
  set m := ∫ s, n s ∂ν
  have m0 : 0 ≤ m := integral_nonneg n0
  have mean_le : ∑ a, mean ν u a ^ 2 ≤ m := by
    simp only [m, n]
    rw [integral_finsetSum _ fun a _ => ((hu a).pow 2).integrable _]
    exact sum_le_sum fun a _ => sq_integral_le ν (hu a)
  have point (s : S) : (∑ a, dev ν u s a ^ 2) ^ q ≤ 4 ^ q * (n s ^ q + m ^ q) := by
    have le : ∑ a, dev ν u s a ^ 2 ≤ 2 * n s + 2 * m := by
      refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left mean_le two_pos.le) _)
      simp only [n]
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun a _ => ?_
      unfold dev
      nlinarith [sq_nonneg (u s a + mean ν u a)]
    refine (pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _) le q).trans ?_
    have hmax : 2 * n s + 2 * m ≤ 4 * max (n s) m := by
      have := le_max_left (n s) m; have := le_max_right (n s) m; linarith
    refine (pow_le_pow_left₀ (by have := n0 s; positivity) hmax q).trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases max_choice (n s) m with h | h <;> rw [h]
    · exact le_add_of_nonneg_right (by positivity)
    · exact le_add_of_nonneg_left (pow_nonneg (n0 s) q)
  have hd : Bounded fun s => (∑ a, dev ν u s a ^ 2) ^ q :=
    (Bounded.sum _ fun a => (dev_bounded hu a).pow 2).pow q
  refine (integral_mono (hd.integrable _) ((((hn.pow q).add (.const _)).const_mul _).integrable _)
    point).trans ?_
  rw [integral_const_mul, integral_add ((hn.pow q).integrable _) (integrable_const _)]
  simp only [integral_const, probReal_univ, one_smul]
  have := pow_integral_le hn n0 ν q
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  change ∫ s, n s ^ q ∂ν + m ^ q ≤ 2 * ∫ s, n s ^ q ∂ν
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment
end
