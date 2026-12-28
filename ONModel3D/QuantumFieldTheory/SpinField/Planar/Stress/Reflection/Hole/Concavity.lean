module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Hole.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Derivative
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Derivative
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Log concavity in the defect of the relative angle

Rescale to handle the whole real interval including the antipodal point.
The logarithm then decreases at least as fast as its initial tangent
on every subinterval, not only at the parallel endpoint.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Hole

open Angle Filter Function MeromorphicOn Metric Real Set
open scoped ComplexConjugate Topology

variable {f : ℂ → ℂ}

private theorem scaled_zeros (hl : Located f) : ZerosBeyond (fun z => f (2 * z)) := by
  intro z hz
  obtain ⟨a, ha, he⟩ := hl _ hz
  exact ⟨a / 2, by linarith, by push_cast; rw [← he]; ring⟩

private theorem scaled_growth (hg : Growth f) : Growth (fun z => f (2 * z)) := by
  obtain ⟨K, hK, hh⟩ := hg
  refine ⟨K * √2, by positivity, fun u hu z hz => ?_⟩
  rw [mul_assoc]
  have hs : 1 ≤ √2 := Real.one_le_sqrt.mpr (by norm_num)
  have he : 2 ≤ √2 * u := hu.trans (le_mul_of_one_le_left (by linarith) hs)
  refine hh _ he _ ?_
  rw [norm_mul, Complex.norm_ofNat, hz, mul_pow, Real.sq_sqrt (by norm_num)]

theorem full_concave (hf : AnalyticOnNhd ℂ f Set.univ) (hl : Located f) (hg : Growth f)
    (hn : ∀ x ∈ Icc (0 : ℝ) 2, f x ≠ 0) :
    ConcaveOn ℝ (Icc (0 : ℝ) 2) (fun x => log ‖f x‖) := by
  have hh := half_concave (f := fun z => f (2 * z))
    (fun z _ => (hf (2 * z) (mem_univ _)).fun_comp (f := fun z : ℂ => 2 * z)
      (analyticAt_const.mul analyticAt_id))
    (scaled_zeros hl) (scaled_growth hg)
  let g (x : ℝ) := log ‖f x‖
  have ht {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 2) :
      Tendsto (fun r : ℝ => g (r * x)) (𝓝[<] 1) (𝓝 (g x)) := by
    have hc : ContinuousAt g x := (((hf _ (mem_univ _)).continuousAt.comp
      Complex.continuous_ofReal.continuousAt).norm).log (norm_ne_zero_iff.mpr (hn x hx))
    have hr : Tendsto (fun r : ℝ => r) (𝓝[<] 1) (𝓝 1) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    exact hc.tendsto.comp (by simpa only [one_mul] using hr.mul_const x)
  refine ⟨convex_Icc _ _, fun x hx y hy p q hp hq he => ?_⟩
  have hz := convex_Icc (0 : ℝ) 2 hx hy hp hq he
  refine le_of_tendsto_of_tendsto (((ht hx).const_mul p).add ((ht hy).const_mul q))
    (ht hz) ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  have hs {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 2) : r * w / 2 ∈ Ico (0 : ℝ) 1 := by
    refine ⟨div_nonneg (mul_nonneg hr.1.le hw.1) zero_le_two, ?_⟩
    linarith only [mul_le_mul_of_nonneg_left hw.2 hr.1.le, hr.2]
  have hi := hh.2 (hs hx) (hs hy) hp hq he
  simp only [g, smul_eq_mul] at hi ⊢
  push_cast at hi ⊢
  simpa only [show ∀ w : ℂ, 2 * (w / 2) = w from fun w => by ring,
    show (2 : ℂ) * (p * (r * (x : ℂ) / 2) + q * (r * (y : ℂ) / 2)) =
      r * (p * (x : ℂ) + q * (y : ℂ)) from by ring] using hi

variable {K : ℝ}

private theorem log_slope (hf : AnalyticOnNhd ℂ f Set.univ)
    (hl : Located f) (hg : Growth f)
    (hn : ∀ x ∈ Icc (0 : ℝ) 2, f x ≠ 0) (hk : deriv f 0 = -(K : ℂ) * f 0)
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 2) (hy : y ∈ Icc (0 : ℝ) 2) (hxy : x < y) :
    log ‖f y‖ - log ‖f x‖ ≤ -K * (y - x) := by
  let g (x : ℝ) := log ‖f x‖
  have h0 : (0 : ℝ) ∈ Icc 0 2 := ⟨le_rfl, zero_le_two⟩
  have hn' : f 0 ≠ 0 := by simpa using hn 0 h0
  have hc : ConcaveOn ℝ (Icc (0 : ℝ) 2) g := full_concave hf hl hg hn
  have hd : HasDerivWithinAt g (-K) (Icc (0 : ℝ) 2) 0 := by
    have he (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 2) :
        g z = log ‖f z / f 0‖ + log ‖f 0‖ := by
      rw [norm_div, log_div (norm_ne_zero_iff.mpr (hn z hz))
        (norm_ne_zero_iff.mpr hn'), sub_add_cancel]
    exact ((log_deriv hf hn' hk).add_const _).hasDerivWithinAt.congr he (he 0 h0)
  have hs {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 2) (hp : 0 < z) :
      (g z - g 0) / (z - 0) ≤ -K := by
    rw [← slope_def_field]
    exact hc.slope_le_of_hasDerivWithinAt h0 hz hp hd
  rw [← div_le_iff₀ (sub_pos.mpr hxy)]
  rcases hx.1.eq_or_lt with rfl | h
  · exact hs hy hxy
  · exact (hc.slope_anti_adjacent h0 hy h hxy).trans (hs hx h)

theorem defect_tilt (hf : AnalyticOnNhd ℂ f Set.univ)
    (hl : Located f) (hg : Growth f)
    (hn : ∀ x ∈ Icc (0 : ℝ) 2, f x ≠ 0) (hk : deriv f 0 = -(K : ℂ) * f 0)
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 2) (hy : y ∈ Icc (0 : ℝ) 2) (hxy : x ≤ y) :
    (1 + K * (y - x)) * ‖f y‖ ≤ ‖f x‖ := by
  rcases hxy.eq_or_lt with rfl | h
  · simp
  have hl' := log_slope hf hl hg hn hk hx hy h
  have h₁ : K * (y - x) ≤ log (‖f x‖ / ‖f y‖) := by
    rw [log_div (norm_ne_zero_iff.mpr (hn x hx)) (norm_ne_zero_iff.mpr (hn y hy))]
    linarith only [hl']
  rw [← le_div_iff₀ (norm_pos_iff.mpr (hn y hy)), add_comm 1]
  exact (add_one_le_exp _).trans ((exp_le_exp.mpr h₁).trans_eq (exp_log
    (div_pos (norm_pos_iff.mpr (hn x hx)) (norm_pos_iff.mpr (hn y hy)))))

theorem defect_pair (hf : AnalyticOnNhd ℂ f Set.univ)
    (hl : Located f) (hg : Growth f)
    (hn : ∀ x ∈ Icc (0 : ℝ) 2, f x ≠ 0)
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 2) (hy : y ∈ Icc (0 : ℝ) 2) (he : x + y = 2) :
    ‖f x‖ * ‖f y‖ ≤ ‖f 1‖ ^ 2 := by
  have hm := (full_concave hf hl hg hn).2 hx hy one_half_pos.le one_half_pos.le
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  simp only [smul_eq_mul, show (1 / 2 : ℝ) * x + 1 / 2 * y = 1 by linarith,
    Complex.ofReal_one] at hm
  have h₁ : 0 < ‖f 1‖ := norm_pos_iff.mpr (by simpa using hl.ne (t := 1) le_rfl)
  have h₂ := norm_pos_iff.mpr (hn x hx)
  have h₃ := norm_pos_iff.mpr (hn y hy)
  rw [← Real.log_le_log_iff (by positivity) (by positivity), log_mul h₂.ne' h₃.ne', log_pow]
  norm_num
  linarith only [hm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Hole
end
