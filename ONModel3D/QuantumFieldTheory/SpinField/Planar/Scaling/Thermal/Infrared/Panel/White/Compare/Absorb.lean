module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Compare.Square.Point
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.Linarith

/-! A common moment of the input loss absorbs both errors in the test comparison. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Compare

open MeasureTheory

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {ρ : ProbabilityMeasure X} {g D : X → ℝ} {A B T c r : ℝ}

private theorem cutoff {k : ℕ} (hk : 2 ≤ k) {v t u : ℝ} (hv : 0 ≤ v) (hb : v ≤ 4)
    (ht : 0 ≤ t) (hu : 0 < u) :
    v * t ≤ u * v + 4 / u^(k-1) * t^k := by
  rcases le_total t u with h|h
  · rw [mul_comm u v]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left h hv) (by positivity)
  refine le_add_of_nonneg_of_le (mul_nonneg hu.le hv) ?_
  have h₁ := pow_le_pow_left₀ hu.le h (k-1)
  have h₂ : t * u^(k-1) ≤ t^k := by
    refine (mul_le_mul_of_nonneg_left h₁ ht).trans_eq ?_
    rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos hu _),mul_assoc]
  exact mul_le_mul hb h₂ (by positivity) (by norm_num)

private theorem trade {k : ℕ} (hk : 2 ≤ k) {u : ℝ} (hu : 0 < u)
    (hg : Measurable g) (hg' : ∀ x, |g x| ≤ 4) (hn : ∀ x, 0 ≤ g x)
    (hD : Continuous D) (hd : ∀ x, 0 ≤ D x) :
    (∫ x, g x * D x ∂ρ.toMeasure) ≤ u * (∫ x, g x ∂ρ.toMeasure) +
      4/u^(k-1) * (∫ x, D x^k ∂ρ.toMeasure) := by
  have hi : Integrable g ρ.toMeasure := by
    simpa only [mul_one] using
      (masked (μ := ρ.toMeasure) hg hg' (continuous_const (y := (1:ℝ))))
  have hj : Integrable (fun x => D x^k) ρ.toMeasure :=
    (hD.pow k).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hi.const_mul _) (hj.const_mul _)]
  exact integral_mono (masked hg hg' hD) ((hi.const_mul _).add (hj.const_mul _))
    fun x => cutoff hk (hn x) ((le_abs_self _).trans (hg' x)) (hd x) hu

theorem absorb (hg : Measurable g) (hg' : ∀ x, |g x| ≤ 2) (hD : Continuous D)
    (hd : ∀ x, 0 ≤ D x) (hT : 0 ≤ T) (hB : 0 ≤ B) (hc : 0 < c) (hr : 0 < r)
    (hr' : r ≤ 1/2) (hA : A^2 ≤ 1/1024*B + T*(∫ x, g x^2 * D x ∂ρ.toMeasure))
    (hu : 256*(T+2)*c ≤ 1) (k : ℕ) (hk : 2 ≤ k) :
    256 * (A^2 + (∫ x, g x^2 * D x ∂ρ.toMeasure) +
      (∫ x, g x^2 ∂ρ.toMeasure) * (∫ x, D x ∂ρ.toMeasure)) ≤
      (1-r)*B + r*(∫ x, g x^2 ∂ρ.toMeasure) +
        1024*(T+2)/(c*r)^(k-1) * (∫ x, D x^k ∂ρ.toMeasure) := by
  let V := ∫ x, g x^2 ∂ρ.toMeasure
  have hv : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
  have hv' : |V| ≤ 4 := by
    rw [abs_of_nonneg hv]
    have hi : Integrable (fun x => g x^2) ρ.toMeasure := by
      simpa only [mul_one] using
        (masked (μ := ρ.toMeasure) (hg.pow_const 2) (square_bound hg') (continuous_const (y := (1:ℝ))))
    exact (integral_mono hi (integrable_const (4:ℝ)) fun x =>
      (le_abs_self _).trans (square_bound hg' x)).trans_eq (by simp)
  have hw := trade (ρ := ρ) hk (mul_pos hc hr) (hg.pow_const 2) (square_bound hg')
    (fun _ => sq_nonneg _) hD hd
  have hz := trade (ρ := ρ) (g := fun _ => V) hk (mul_pos hc hr) measurable_const (fun _ => hv')
    (fun _ => hv) hD hd
  simp only [integral_const_mul,integral_const,probReal_univ,one_smul] at hz
  have hv₁ := mul_le_mul_of_nonneg_right hu (mul_nonneg hr.le hv)
  have hb := mul_le_mul_of_nonneg_right hr' hB
  rw [show 1024*(T+2)/(c*r)^(k-1) = 256*(T+2)*(4/(c*r)^(k-1)) by ring]
  unfold V at hz hv₁
  linarith only [hA,hz,hw,hv₁,hb,hB,mul_le_mul_of_nonneg_left hw hT]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Compare
end
