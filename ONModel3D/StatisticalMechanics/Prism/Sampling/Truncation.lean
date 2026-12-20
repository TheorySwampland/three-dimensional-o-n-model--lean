module

public import ONModel3D.StatisticalMechanics.Prism.Sampling.Wave
public import ONModel3D.StatisticalMechanics.Prism.LaplaceBound
public import ONModel3D.StatisticalMechanics.Prism.Factorial

/-! Truncation at the nearest odd degree above the strip width. In the
critical estimate only exp(B/2)/r tends to zero. No fixed slack in the
coefficient of log r is used (prism/sampling.md, lines 57–64 and 102–112). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling

open Filter MeasureTheory
open scoped Topology

def degree (r : ℕ) : ℕ := 2*(r/2)+1

theorem degree_bounds (r : ℕ) : (r : ℝ) ≤ degree r ∧ (degree r : ℝ) ≤ (r:ℝ)+1 := by
  unfold degree
  constructor <;> exact_mod_cast (by omega)

theorem halfIndex_mid {r : ℕ} (hr : 3 ≤ r) :
    (r:ℝ)/3 ≤ halfIndex (r/2) ∧ halfIndex (r/2) ≤ 2*(r:ℝ)/3 := by
  change (r:ℝ)/3 ≤ (degree r:ℝ) / 2 ∧ (degree r:ℝ) / 2 ≤ 2*(r:ℝ)/3
  have h : (3:ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨h₁,h₂⟩ := degree_bounds r
  constructor <;> linarith

theorem halfIndex_lt {r k : ℕ} (hk : k < r / 2) : halfIndex k < r := by
  have h : 2*k+1 < r := by omega
  unfold halfIndex
  have h' : ((2*k+1:ℕ) : ℝ) < r := by exact_mod_cast h
  exact lt_of_le_of_lt (div_le_self (by positivity) (by norm_num)) h'

theorem wave_error_bound {r : ℕ} {B C : ℝ} {w : ℝ → ℂ} (hr : 3 ≤ r)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hw : Continuous w) (hi : Integrable w)
    (hu : ∀ t, ‖w t‖ ≤ C)
    (ht : ∀ t, ‖w t‖ ≤ C * (1+(r:ℝ))^2 * Real.exp (r * (B - |t|))) (x : ℝ) :
    ‖wave w x - partialWave w x (r/2)‖ ≤
      12*C * ((1+(degree r:ℝ))^2 * (|x| * Real.exp (B/2))^(degree r) /
        ((degree r).factorial:ℝ)) := by
  obtain ⟨ha,hb⟩ := halfIndex_mid hr
  obtain ⟨hp,hq⟩ := laplace_bound (show (1:ℝ) ≤ r by exact_mod_cast (show 1 ≤ r by omega))
    hB hC hw.measurable hu ht _ ha hb
  refine (wave_error hw hi hp x).trans ((mul_le_mul_of_nonneg_left hq (by positivity)).trans ?_)
  have hl : (1+(r:ℝ))^2 ≤ (1+(degree r:ℝ))^2 :=
    pow_le_pow_left₀ (by positivity) (add_le_add_right (degree_bounds r).1 _) _
  have he : Real.exp (halfIndex (r/2) * B) = Real.exp (B/2)^(degree r) := by
    rw [← Real.exp_natCast_mul]
    change Real.exp ((degree r:ℝ) / 2 * B) = _
    congr 1
    ring
  rw [he]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 12*C))
      (by positivity : 0 ≤ Real.exp (B/2) ^ degree r)) (by positivity)).trans_eq ?_
  rw [mul_pow]
  unfold degree
  ring

theorem tendsto_wave_error {r : ℕ → ℕ} {B : ℕ → ℝ} {C : ℝ} {w : ℕ → ℝ → ℂ}
    (hr : Tendsto r atTop atTop)
    (hs : Tendsto (fun n => B n - 2 * Real.log (r n : ℝ)) atTop atBot)
    (hC : 0 ≤ C)
    (hw : ∀ᶠ n in atTop, 0 ≤ B n ∧ Continuous (w n) ∧ Integrable (w n) ∧
      (∀ t, ‖w n t‖ ≤ C) ∧
      ∀ t, ‖w n t‖ ≤ C*(1+(r n:ℝ))^2 * Real.exp (r n * (B n - |t|))) (x : ℝ) :
    Tendsto (fun n => wave (w n) x - partialWave (w n) x (r n/2)) atTop (𝓝 0) := by
  have hm : ∀ᶠ n in atTop, |(degree (r n):ℝ) - (r n:ℝ)| ≤ 1 := by
    filter_upwards with n
    rw [abs_of_nonneg (sub_nonneg.mpr (degree_bounds _).1)]
    linarith only [(degree_bounds (r n)).2]
  have ht := (tendsto_factorial_error (tendsto_index_of_close hr hm)
    (tendsto_exp_half_div hr hs hm) |x|).const_mul (12*C)
  rw [mul_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [hr.eventually (eventually_ge_atTop 3),hw] with n hn h
  exact wave_error_bound hn h.1 hC h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 x

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling
end
