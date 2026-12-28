module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Opposite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Tangent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Derivative

/-!
# From a zero-angle curvature bound to a tangent bound at every background
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow

open Filter MeasureTheory
open scoped Topology

open StatisticalMechanics PhaseDiagram XY

variable {I E : Type} [Fintype I] [Fintype E] {A : E → ℝ}

/-- An upper bound on the local quadratic cost in the purely angular system. -/
def Energy (q : E → Charge I) (A d : E → ℝ) (C : ℝ) : Prop :=
  ∀ᶠ t in 𝓝 (0:ℝ), Real.log (partition q A 1) - Real.log (partition q A (turn d t)) ≤ t^2 * C / 2

theorem log_opposite (q : E → Charge I) (hA : ∀ e, 0 ≤ A e) (v w : E → Circle) :
    2 * (Real.log (partition q A v) + Real.log (partition q A w)) ≤
      2 * Real.log (partition q A 1) +
        (Real.log (partition q A (w*v)) + Real.log (partition q A (w/v))) := by
  have h := Real.log_le_log (pow_pos (mul_pos (XY.partition_pos q A v)
    (XY.partition_pos q A w)) 2) (opposite q hA v w)
  have hp (b : E → Circle) := (XY.partition_pos q A b).ne'
  simp only [Real.log_mul (hp _) (hp _), Real.log_mul (pow_ne_zero _ (hp _))
    (mul_ne_zero (hp _) (hp _)), Real.log_pow, Nat.cast_ofNat] at h
  exact h

theorem log_double (q : E → Charge I) (hA : ∀ e, 0 ≤ A e) (d : E → ℝ)
    (v : E → Circle) (t : ℝ) :
    2 * (Real.log (partition q A (turn d t)) + Real.log (partition q A (v * turn d t))) ≤
      2 * Real.log (partition q A 1) +
        (Real.log (partition q A (v * turn d (2*t))) + Real.log (partition q A v)) := by
  simpa only [two_mul t, turn_add, mul_div_cancel_right, mul_assoc] using!
    log_opposite q hA (turn d t) (v * turn d t)

variable {q : E → Charge I} {d : E → ℝ} {C : ℝ}

theorem Energy.global (hc : Energy q A d C) (hA : ∀ e, 0 ≤ A e) (t : ℝ) :
    Real.log (partition q A 1) - Real.log (partition q A (turn d t)) ≤ t^2 * C / 2 := by
  let f (s : ℝ) := Real.log (partition q A (turn d s)) + s^2 * C / 2
  have hf : f 0 = Real.log (partition q A 1) := by simp [f, turn_zero]
  have hs : ∀ᶠ s in 𝓝 (0:ℝ), f 0 ≤ f s := by
    filter_upwards [hc] with s hs
    rw [hf]
    exact sub_le_iff_le_add'.mp hs
  have hh (s : ℝ) : 4 * f s ≤ f (2*s) + 3 * f 0 := by
    have he := log_double q hA d 1 s
    simp only [one_mul] at he
    rw [hf]
    dsimp only [f]
    linarith only [he]
  have he := extend hh hs t
  rw [hf] at he
  exact sub_le_iff_le_add'.mpr he

theorem Energy.background (hc : Energy q A d C) (hA : ∀ e, 0 ≤ A e)
    (v : E → Circle) (t : ℝ) :
    t * angleAverage q A v (slope q A d v) ≤
      Real.log (partition q A (v * turn d t)) - Real.log (partition q A v) + t^2 * C / 2 := by
  let f (s : ℝ) := Real.log (partition q A (v * turn d s)) + s^2 * C / 2
  have hf : f 0 = Real.log (partition q A v) := by simp [f, turn_zero]
  have hd : HasDerivAt f (angleAverage q A v (slope q A d v)) 0 := by
    have hu := (log_deriv q A d v).add ((((hasDerivAt_id' (0:ℝ)).fun_pow 2).mul_const C).div_const 2)
    simpa using! hu
  have hh (s : ℝ) : 2 * f s ≤ f (2*s) + f 0 := by
    rw [hf]
    dsimp only [f]
    linarith only [log_double q hA d v s, hc.global hA s]
  have he := tangent hd hh t
  rw [hf] at he
  dsimp only [f] at he
  linarith only [he]

theorem Energy.mgf (hc : Energy q A d C) (hA : ∀ e, 0 ≤ A e) (v : E → Circle) (t : ℝ) :
    Real.exp (t * angleAverage q A v (slope q A d v)) * partition q A v ≤
      Real.exp (t^2 * C / 2) * partition q A (v * turn d t) := by
  have he := Real.exp_le_exp.mpr (hc.background hA v t)
  rw [Real.exp_add, Real.exp_sub, Real.exp_log (XY.partition_pos _ _ _),
    Real.exp_log (XY.partition_pos _ _ _), div_mul_eq_mul_div] at he
  exact (le_div_iff₀ (XY.partition_pos _ _ _)).mp (by rwa [mul_comm (Real.exp _)])


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow
end
