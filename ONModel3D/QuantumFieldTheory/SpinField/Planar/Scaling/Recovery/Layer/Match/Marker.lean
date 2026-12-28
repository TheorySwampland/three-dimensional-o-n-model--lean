module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Ratio
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Recovering a positive response from the sine marker. A global
quadratic remainder suffices, so only the variance of the probe enters.
All approximation assumptions in this argument concern one reference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match

open MeasureTheory StatisticalMechanics LayerBridge.Exterior
open Scaling.Equator.Window.Ramp.Budget.Trial.Relay
local notation "Ω" => SpinConfiguration 2

private theorem sine_error (x : ℝ) : |Real.sin x - x| ≤ 2*x^2 := by
  rw [← sq_abs]
  rcases le_total |x| 1 with h | h
  · rw [abs_sub_comm]
    exact (Real.abs_sub_sin_le x).trans (by
      linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg |x|),sq_nonneg |x|])
  · refine (abs_sub _ _).trans ?_
    linarith only [Real.abs_sin_le_abs (x := x),mul_le_mul_of_nonneg_left h (abs_nonneg x)]

variable {β ρ c K M ε t δ : ℝ} {μ : ProbabilityMeasure Ω} {D A : Finset Site}
    {F V : Fin 2 → Ω → ℝ}

theorem sine_remainder {X Y : Ω → ℝ} (hx : Continuous X) (hy : Continuous Y)
    (hε : 0 ≤ ε) (hv : (∫ σ, Y σ ^ 2 ∂μ.toMeasure) ≤ M)
    (hc : (∫ σ, |X σ - ε * Real.sin (t * Y σ)| ∂μ.toMeasure) ≤ δ) :
    (∫ σ, |X σ - ε*t*Y σ| ∂μ.toMeasure) ≤ δ + 2*ε*t^2*M := by
  have hi : Integrable (fun σ => |X σ - ε * Real.sin (t * Y σ)|) μ.toMeasure :=
    (hx.sub (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul hy)))).abs.integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hj : Integrable (fun σ => 2*ε*t^2 * Y σ ^ 2) μ.toMeasure :=
    ((hy.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hi.add hj)
    (ae_of_all _ fun σ => ?_)).trans ?_
  · refine (abs_sub_le _ (ε * Real.sin (t * Y σ)) _).trans (add_le_add le_rfl ?_)
    rw [mul_assoc ε t,← mul_sub,abs_mul,abs_of_nonneg hε]
    exact (mul_le_mul_of_nonneg_left (sine_error _) hε).trans_eq (by ring)
  simp only [Pi.add_apply]
  rw [integral_add hi hj,integral_const_mul]
  exact add_le_add hc (mul_le_mul_of_nonneg_left hv (by positivity))

theorem first_upper (hμ : ResamplesWindow β A μ) (hA : A ⊆ D)
    (hf : VectorTest A F) (hw : ∀ x, |wire β μ D A x 0| ≤ K)
    (hk : 0 ≤ K) (hm : (∫ σ, |F 0 σ| ∂μ.toMeasure) ≤ M) :
    |response β D F| ≤ K * M := by
  have h := first_close hμ hA (hf.continuous 0) (hf.support 0)
    (continuous_const (y := (0:ℝ))) (fun _ _ _ => rfl) hw
  have hz : first β D (fun _ => 0) 0 = 0 := by simp [first,wall]
  rw [hz,sub_zero] at h
  simp only [sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_left hm hk)

theorem marker_lower (hμ : ResamplesWindow β A μ) (hA : A ⊆ D)
    (hf : VectorTest A F) (hv : VectorTest A V)
    (hw : ∀ x, |wire β μ D A x 0| ≤ K*ρ)
    (hk : 0 ≤ K) (hρ : 0 ≤ ρ) (hε : 0 ≤ ε) (ht : 0 ≤ t)
    (h₁ : c*ρ ≤ response β D V)
    (h₂ : (∫ σ, V 0 σ ^ 2 ∂μ.toMeasure) ≤ M)
    (hc : (∫ σ, |F 0 σ - ε * Real.sin (t * V 0 σ)| ∂μ.toMeasure) ≤ δ)
    (hs : K * (δ + 2*ε*t^2*M) ≤ ε*t*c/2) :
    ε*t*c/2 * ρ ≤ response β D F := by
  have he := sine_remainder (hf.continuous 0) (hv.continuous 0) hε h₂ hc
  have hG : DependsOn (fun σ => ε*t*V 0 σ) (A : Set Site) :=
    fun _ _ h => congrArg (ε*t*·) (hv.support 0 h)
  have h := (first_close hμ hA (hf.continuous 0) (hf.support 0)
    (continuous_const.mul (hv.continuous 0)) hG hw).trans
    (mul_le_mul_of_nonneg_left he (mul_nonneg hk hρ))
  have hz : first β D (fun σ => ε*t*V 0 σ) 0 = ε*t*response β D V := by
    simp only [response,first,wall,integral_const_mul,mul_left_comm _ (ε*t)]
  erw [hz] at h
  unfold response at h₁ h ⊢
  linarith only [(abs_le.mp h).1,mul_le_mul_of_nonneg_right hs hρ,
    mul_le_mul_of_nonneg_left h₁ (mul_nonneg hε ht)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match
end
