module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Angle.Modes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Forgetting the sign removes the entire first mode. The discrepancy
between this two-point average and the uniform rotation costs only the
square of the second harmonic. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Angle

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Surface

variable {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration 2)} {C D : Finset Site}

/-- Conditional density after a single common random sign. -/
def signAverage (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2)) (D C : Finset Site)
    (σ : SpinConfiguration 2) (y : Pattern 2 C) :=
  (channel β μ D C σ y + channel β μ D C (turn (-1) σ) y) / 2

theorem signAverage_pos (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (D C : Finset Site) (σ : SpinConfiguration 2) (y : Pattern 2 C) :
    0 < signAverage β μ D C σ y :=
  div_pos (add_pos (channel_pos _ _ _ _ _ _) (channel_pos _ _ _ _ _ _)) two_pos

theorem joint_signAverage (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (D C : Finset Site) : Continuous (signAverage β μ D C).uncurry := by
  have hc := LayerBridge.Exterior.continuous_ratio β D C μ
  have ht : Continuous fun p : SpinConfiguration 2 × Pattern 2 C => turn (-1) p.1 :=
    (continuous_curry (-1 : Circle) continuous_turn).comp continuous_fst
  exact (hc.add (hc.comp (ht.prodMk continuous_snd))).div_const _

theorem signAverage_tail (hβ : 0 ≤ β) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (h : C ⊆ D) (ht : harmonic β μ D C 1 ≤ 1 / 8)
    (σ : SpinConfiguration 2) (y : Pattern 2 C) :
    |ground β μ D C σ y - signAverage β μ D C σ y| ≤
      4 * ground β μ D C σ y * harmonic β μ D C 2 := by
  have ha := remainder hβ μ h ht σ y 1
  have hb := remainder hβ μ h ht σ y (-1)
  rw [turn_one, Circle.coe_one, mul_one] at ha
  rw [Circle.coe_neg, Circle.coe_one, mul_neg, mul_one, Complex.neg_re] at hb
  unfold signAverage
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp ha).1, (abs_le.mp ha).2,
    (abs_le.mp hb).1, (abs_le.mp hb).2]

private theorem scalar_even {g v w : ℝ} (hg : 0 < g) (hv : 0 < v)
    (h : |g - v| ≤ 4 * g * w) :
    (Real.sqrt g - 1) ^ 2 ≤ 2 * (Real.sqrt v - 1) ^ 2 + 32 * w ^ 2 * g := by
  have hr : g * (Real.sqrt g - Real.sqrt v) ^ 2 ≤ (g - v) ^ 2 := by
    have he : g - v = (Real.sqrt g + Real.sqrt v) * (Real.sqrt g - Real.sqrt v) := by
      nlinarith only [Real.sq_sqrt hg.le, Real.sq_sqrt hv.le]
    rw [he, mul_pow]
    exact mul_le_mul_of_nonneg_right ((Real.sq_sqrt hg.le).symm.trans_le
      (pow_le_pow_left₀ (Real.sqrt_nonneg _)
        (le_add_of_nonneg_right (Real.sqrt_nonneg _)) 2)) (sq_nonneg _)
  have hp := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hp
  have he : (Real.sqrt g - Real.sqrt v) ^ 2 ≤ 16 * w ^ 2 * g :=
    le_of_mul_le_mul_left ((hr.trans hp).trans_eq (by ring)) hg
  linarith only [he, sq_nonneg (Real.sqrt g - 2 * Real.sqrt v + 1)]

theorem zero_cost (hβ : 0 ≤ β) (hr : ResamplesWindow β C μ) (h : C ⊆ D)
    (ht : harmonic β μ D C 1 ≤ 1 / 8) (σ : SpinConfiguration 2) :
    loss (base μ C) (ground β μ D C σ) (fun _ => 1) ≤
      2 * loss (base μ C) (signAverage β μ D C σ) (fun _ => 1) + 32 * harmonic β μ D C 2 ^ 2 := by
  let u (y : Pattern 2 C) := (Real.sqrt (signAverage β μ D C σ y) - 1) ^ 2
  have hu : Continuous u :=
    (((continuous_curry σ (joint_signAverage β μ D C)).sqrt.sub continuous_const).pow 2)
  have hi := hu.integrable_of_hasCompactSupport (μ := base μ C) (.of_compactSpace _)
  have hj : Integrable (ground β μ D C σ) (base μ C) :=
    (continuous_curry σ (joint_ground β μ D C)).integrable_of_hasCompactSupport (.of_compactSpace _)
  calc
    _ ≤ ∫ y, 2 * u y + 32 * harmonic β μ D C 2 ^ 2 * ground β μ D C σ y ∂base μ C := by
      simp only [loss, Real.sqrt_one]
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
        ((hi.const_mul _).add (hj.const_mul _))
      exact ae_of_all _ fun y => scalar_even (ground_pos _ _ _ _ _ _)
        (signAverage_pos _ _ _ _ _ _) (signAverage_tail hβ μ h ht σ y)
    _ = _ := by
      rw [integral_add (hi.const_mul _) (hj.const_mul _), integral_const_mul,
        integral_const_mul, ground_mass hr h, mul_one]
      simp only [loss, Real.sqrt_one, u]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Angle
end
