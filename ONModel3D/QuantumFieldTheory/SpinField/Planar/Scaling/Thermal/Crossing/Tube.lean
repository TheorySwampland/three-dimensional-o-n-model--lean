module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Wave
public import Mathlib.Analysis.Complex.CauchyIntegral

/-! For fixed real center `t`, continue the transverse coordinate `w`
from real to imaginary values in one complex disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Branch

open Filter Complex Metric
open scoped Topology ComplexConjugate

def left (t : ℝ) (w : ℂ) : ℂ := t + I * w

def right (t : ℝ) (w : ℂ) : ℂ := t - I * w

theorem left_neg (t : ℝ) (w : ℂ) : left (-t) (-w) = -left t w := by
  rw [left, left, ofReal_neg, mul_neg, neg_add]

theorem right_neg (t : ℝ) (w : ℂ) : right (-t) (-w) = -right t w := by
  rw [right, right, ofReal_neg, mul_neg, neg_sub_neg, neg_sub]

theorem right_real (t u : ℝ) : right t u = conj (left t u) := by
  simp only [left, right, map_add, map_mul, conj_ofReal, conj_I, neg_mul, sub_eq_add_neg]

theorem left_split (a b : ℝ) : left ((a + b) / 2) (-I * ↑((a - b) / 2)) = a := by
  unfold left
  rw [← mul_assoc, mul_neg, I_mul_I]
  push_cast
  ring

theorem right_split (a b : ℝ) : right ((a + b) / 2) (-I * ↑((a - b) / 2)) = b := by
  unfold right
  rw [← mul_assoc, mul_neg, I_mul_I]
  push_cast
  ring

/-- Take a common disk for the center and transverse displacement. -/
theorem disk {P : ℂ → Prop} (hp : ∀ᶠ z in 𝓝 (0 : ℂ), P z) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t : ℝ, |t| < r →
      ∀ w ∈ ball (0 : ℂ) r, P (left t w) ∧ P (right t w) := by
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp hp
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (half_pos hδ))] with r hr
  intro t ht w hw
  rw [mem_ball, dist_zero_right] at hw
  have hb : ‖(t : ℂ)‖ + ‖I * w‖ < δ := by
    rw [norm_real, Real.norm_eq_abs, norm_mul, norm_I, one_mul]
    linarith
  constructor <;> apply hd <;> rw [dist_zero_right]
  · exact (norm_add_le _ _).trans_lt hb
  · exact (norm_sub_le _ _).trans_lt hb

/-- An open neighborhood small enough to keep the absolute exponential
cost inside a given energy moment. -/
structure Tube (Δ ε : ℝ) (z : ℂ) : Prop where
  regular : Regular z
  rate : (phi z).re < ε / 2
  leg : -(2 * Δ) * z.re < 1

theorem tube_near (Δ : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ z in 𝓝 (0 : ℂ), Tube Δ ε z := by
  have ha : ContinuousAt (fun z => (phi z).re) 0 :=
    continuous_re.continuousAt.comp regular_zero.phi_diff.continuousAt
  have hb : ContinuousAt (fun z : ℂ => -(2 * Δ) * z.re) 0 := by fun_prop
  have h₁ : (phi 0).re < ε / 2 := by rw [phi_zero, zero_re]; exact half_pos hε
  have h₂ : -(2 * Δ) * (0 : ℂ).re < 1 := by simp
  filter_upwards [regular_near, ha.eventually (gt_mem_nhds h₁),
    hb.eventually (gt_mem_nhds h₂)] with z hz hr hd
  exact ⟨hz, hr, hd⟩

theorem wave_measurable (Δ : ℝ) (z w : ℂ) : Measurable (wave Δ z w) := by
  refine measurable_from_prod_countable_left fun l => Continuous.measurable ?_
  simp only [wave, average]
  apply continuous_const.fun_mul
  apply continuous_finsetSum
  intro i _
  apply continuous_const.fun_mul
  unfold exponent
  fun_prop

theorem wave_bound {Δ ε : ℝ} {z w : ℂ} (hz : Tube Δ ε z) (hw : Tube Δ ε w)
    (x : ℝ × ℕ) (hx : (x.2 : ℝ) ≤ x.1) :
    ‖wave Δ z w x‖ ≤ Real.exp 2 * Real.exp (ε * x.1) := by
  refine norm_average_le _ _ fun m hm hn => ?_
  rw [norm_exp, ← Real.exp_add, Real.exp_le_exp]
  simp only [exponent, sub_re, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  have h₁ : 0 ≤ x.1 + m := by linarith
  have h₂ : 0 ≤ x.1 - m := by linarith
  linarith [mul_le_mul_of_nonneg_left hz.rate.le h₁,
    mul_le_mul_of_nonneg_left hw.rate.le h₂, hz.leg, hw.leg]

theorem wave_holomorphic {Δ ε t : ℝ} {U : Set ℂ}
    (hU : ∀ w ∈ U, Tube Δ ε (left t w) ∧ Tube Δ ε (right t w)) (x : ℝ × ℕ) :
    DifferentiableOn ℂ (fun w => wave Δ (left t w) (right t w) x) U := by
  intro w hw
  apply DifferentiableAt.differentiableWithinAt
  have hl := (hU w hw).1.regular.phi_diff.comp w (show DifferentiableAt ℂ (left t) w by
    unfold left; fun_prop)
  have hr := (hU w hw).2.regular.phi_diff.comp w (show DifferentiableAt ℂ (right t) w by
    unfold right; fun_prop)
  unfold wave average
  apply DifferentiableAt.const_mul
  apply DifferentiableAt.fun_sum
  intro i _
  apply DifferentiableAt.const_mul
  unfold exponent
  apply DifferentiableAt.cexp
  exact ((hl.const_mul _).add (hr.const_mul _)).sub
    ((show DifferentiableAt ℂ (fun u => left t u + right t u) w by
      unfold left right; fun_prop).const_mul _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Branch
