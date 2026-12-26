module

public import ONModel3D.StatisticalMechanics.Susceptibility.Probe.Remainder
public import ONModel3D.StatisticalMechanics.Susceptibility.Probe.Overlap
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The weighted mean deficit and its integral, from the averaged differential
inequality in average.md. The power `16/5` leaves one full power of the
field after the two powers in the frame deficit have been divided out. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Probe

def rate (C n s t : ℝ) := C * 2^(16/5 : ℝ) * n * s^3 * (t*s)^(1/5 : ℝ)

theorem rate_mul {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (C n : ℝ) :
    rate C n s t * t = C * 2^(16/5 : ℝ) * n * s * (s * (t*s)^(6/5 : ℝ)) := by
  rw [rate, show (6/5 : ℝ) = 1/5 + 1 by norm_num, Real.rpow_add_one (mul_pos ht hs).ne']
  ring

theorem power_rate {s t u C n : ℝ} (hs : 0 < s) (hu : 0 < u) (hut : u ≤ t)
    (hC : 0 ≤ C) (hn : 0 ≤ n) :
    C * (n * (2*u*s)^(16/5 : ℝ)) ≤ u^2 * (rate C n s t * u) := by
  have hp : (u*s)^(16/5 : ℝ) = (u*s)^3 * (u*s)^(1/5 : ℝ) := by
    rw [show (16/5 : ℝ) = (↑(3 : ℕ) : ℝ) + 1/5 by norm_num, Real.rpow_add (mul_pos hu hs),
      Real.rpow_natCast]
  have hm := Real.rpow_le_rpow (mul_pos hu hs).le (mul_le_mul_of_nonneg_right hut hs.le)
    (show (0:ℝ) ≤ 1/5 by norm_num)
  rw [mul_assoc 2, Real.mul_rpow zero_le_two (mul_pos hu hs).le, hp, rate]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (by positivity)) (by positivity))
      hn) hC).trans_eq ?_
  ring

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {D : ℝ} (A : Frame N V E D) {b : V → ℝ} {s t u C : ℝ}

theorem delta_eq (b : V → ℝ) (t : ℝ) :
    A.delta (t • b) = t^2 * ∑ x, b x * loss A b x t := by
  simp only [Frame.delta, loss, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

theorem loss_bound (hb : ∀ x, 0 ≤ b x) (hs : 0 < s) (hk : ∀ x, A.source b x ≤ 2 * s)
    (hC : 0 ≤ C) (hu : 0 < u) (hut : u ≤ t)
    (ha : A.delta (u • b) ≤ C * ∑ x, (A.m (u • b) x)^(16/5 : ℝ)) :
    (∑ x, b x * loss A b x u) ≤ rate C (Fintype.card V) s t * u := by
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hu)
  rw [← delta_eq]
  refine ha.trans (le_trans ?_ (power_rate hs hu hut hC (Nat.cast_nonneg _)))
  refine mul_le_mul_of_nonneg_left ?_ hC
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_le_sum fun x _ => Real.rpow_le_rpow
    (m_nonneg A (fun y => mul_nonneg hu.le (hb y)) x) (m_bound A hb hu.le hk x) (by norm_num)

theorem gap_deriv (b : V → ℝ) (x : V) (hu : 0 < u) :
    HasDerivAt (fun s => gap A b s x) (loss A b x u / u) u := by
  simpa only [neg_div, neg_neg, gap] using (row_deriv A b x hu).const_sub (A.source b x)

theorem gap_bound {L : ℝ} (ht : 0 < t)
    (hd : ∀ u ∈ Set.Ioo (0:ℝ) t, (∑ x, b x * loss A b x u) ≤ L * u) :
    (∑ x, b x * gap A b t x) ≤ L * t := by
  let G (u : ℝ) := ∑ x, b x * gap A b u x
  have hc : Continuous G := continuous_finsetSum _ fun x _ =>
    (continuous_const.sub (continuous_row A b x)).const_mul _
  have hg (u : ℝ) (hu : u ∈ Set.Ioo (0:ℝ) t) :
      HasDerivAt G ((∑ x, b x * loss A b x u)/u) u := by
    rw [Finset.sum_div]
    simp only [mul_div_assoc]
    exact HasDerivAt.fun_sum fun x _ => (gap_deriv A b x hu.1).const_mul _
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope G _ ht hc.continuousOn hg
  have h := (div_le_iff₀ hu.1).mpr (hd u hu)
  have h0 : G 0 = 0 := by simp [G, gap, row, Frame.source, Frame.K]
  rw [he, h0, sub_zero, sub_zero, div_le_iff₀ ht] at h
  exact h

theorem root_error_sum (ht : 0 < t) (hb : ∀ x, 0 ≤ b x) :
    (∑ x, ∑ y, b x * b y * (Real.sqrt (A.T (t • b) x y) - Real.sqrt (A.K x y))^2) ≤
      ∑ x, b x * gap A b t x := by
  refine Finset.sum_le_sum fun x _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (root_error A ht hb x) (hb x)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Probe
end
