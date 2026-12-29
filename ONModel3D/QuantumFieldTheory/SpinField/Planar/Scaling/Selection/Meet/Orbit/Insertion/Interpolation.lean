module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Algebra
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Cut.Test
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Interpolate a rapidly decaying first moment with a polynomial
bound on the doubled moment. The threshold depends on the requested
weight and the growth order of that doubled moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion

open Reference Reference.LocalTest MeasureTheory Filter
open scoped Topology Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

private theorem cutoff {u v x : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hx : 0 ≤ x)
    {p : ℕ} (hp : 2 ≤ p) :
    (u*x)^p ≤ (u*v)^(2*p)*x + (x/v)^(2*p) := by
  have hu₀ := zero_le_one.trans hu
  have hv₀ := zero_lt_one.trans_le hv
  by_cases h : x ≤ u * v^2
  · refine (le_add_of_nonneg_right (pow_nonneg (div_nonneg hx hv₀.le) (2*p))).trans' ?_
    have hh : u*x ≤ (u*v)^2 := by
      rw [mul_pow,sq u,mul_assoc]
      exact mul_le_mul_of_nonneg_left h hu₀
    by_cases h' : 1 ≤ x
    · rw [pow_mul]
      exact (pow_le_pow_left₀ (mul_nonneg hu₀ hx) hh p).trans
        (le_mul_of_one_le_right (by positivity) h')
    rw [mul_pow,mul_pow]
    exact mul_le_mul ((pow_le_pow_right₀ hu (by omega : p ≤ 2*p)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hv)))
      (pow_le_of_le_one hx (le_of_not_ge h') (by omega))
      (pow_nonneg hx _) (by positivity)
  have hh : u*x ≤ (x/v)^2 := by
    rw [div_pow,le_div_iff₀ (by positivity),sq x,mul_right_comm]
    exact mul_le_mul_of_nonneg_right (le_of_not_ge h) hx
  rw [pow_mul,pow_mul]
  exact (pow_le_pow_left₀ (mul_nonneg hu₀ hx) hh _).trans
    (le_add_of_nonneg_left (mul_nonneg (by positivity) hx))

private theorem moment_integral (f : regular hk) {p : ℕ} (hp : 0 < p) :
    moment p f ^ p = ∫ x, ‖f.val x‖ ^ p ∂q.toMeasure := by
  have hn : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast hp.ne'
  rw [moment,lpNorm_eq_integral_norm_rpow_toReal hn (by simp)
    (regular_moment f p).aestronglyMeasurable,ENNReal.toReal_natCast]
  simp only [Real.rpow_natCast]
  exact Real.rpow_inv_natCast_pow (integral_nonneg fun _ => by positivity) hp.ne'

private theorem split_moment (f : regular hk) {p : ℕ} (hp : 2 ≤ p)
    {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    (u * moment p f)^p ≤ (u*v)^(2*p) * moment 1 f + (moment (2*p) f / v)^(2*p) := by
  have hi := ((regular_moment f 1).integrable_norm_pow').const_mul ((u*v)^(2*p))
  have hj' := ((regular_moment f (2*p)).integrable_norm_pow').div_const (v^(2*p))
  rw [mul_pow,moment_integral _ (by omega : 0 < p),
    ← pow_one (moment 1 f),moment_integral _ (p := 1) one_pos,div_pow,
    moment_integral _ (by omega : 0 < 2*p),← integral_const_mul]
  refine (integral_mono_of_nonneg (.of_forall fun _ => mul_nonneg
    (pow_nonneg (zero_le_one.trans hu) p) (pow_nonneg (norm_nonneg _) p))
    (hi.add hj') (.of_forall fun x => ?_)).trans_eq ?_
  · simp only [Pi.add_apply,pow_one,← mul_pow]
    exact (cutoff hu hv (norm_nonneg (f.val x)) hp).trans_eq (by rw [div_pow])
  rw [integral_add' hi hj',integral_const_mul,integral_div]

theorem small_of_one {f : ℕ → regular hk} (hf : Moderate f)
    (h : ∀ d : ℕ, Summable fun n => weight d n * moment 1 (f n)) : Small f := by
  refine small_of_bounds fun p hp d => ?_
  obtain ⟨a,C,hC,hg⟩ := hf (2*p) (by omega)
  have ht := (h ((d+a)*(2*p))).tendsto_atTop_zero.eventually_le_const zero_lt_one
  refine ⟨1+C^(2*p),?_⟩
  filter_upwards [ht,hg] with n hn hm
  have hs := split_moment (f n) hp (weight_one d n) (weight_one a n)
  rw [← show weight ((d+a)*(2*p)) n = (weight d n * weight a n)^(2*p)
    by rw [weight,weight,weight,pow_mul,pow_add]] at hs
  have hv := zero_lt_one.trans_le (weight_one a n)
  have hu := hs.trans (add_le_add hn (pow_le_pow_left₀
    (div_nonneg (moment_nonneg _ _) hv.le) ((div_le_iff₀ hv).mpr hm) _))
  by_cases hx : 1 ≤ weight d n * moment p (f n)
  · exact (le_self_pow₀ hx (by omega : p ≠ 0)).trans hu
  exact (le_of_not_ge hx).trans (le_add_of_nonneg_right (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion
end
