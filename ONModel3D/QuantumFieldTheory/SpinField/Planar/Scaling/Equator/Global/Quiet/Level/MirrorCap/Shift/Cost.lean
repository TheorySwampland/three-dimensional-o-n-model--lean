module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Tame.Average
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A square perturbation weighted by an exponential has expectation
of order the squared scale of the perturbation. No independence of
the two variables is assumed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Shift

open Filter MeasureTheory Real
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ ρ s : ℝ} {X D : Ω → ℝ}

theorem negate (h : Tame P Level.rate σ D) : Tame P Level.rate σ (fun ω => -D ω) :=
  ⟨h.measurable.neg,by simpa only [neg_div,neg_sq] using h.integrable,
    by simpa only [neg_div,neg_sq] using h.bound⟩

theorem fourth (h : Tame P Level.rate σ D) (hσ : 0 < σ) :
    Integrable (fun ω => (D ω^2)^2) P ∧
      (∫ ω, (D ω^2)^2 ∂P) ≤ (4*σ^2/Level.rate)^2 := by
  have hi := h.tail rate_pos hσ (le_refl 0) h.measurable (fun ω => by
    split
    · exact le_rfl
    · exact le_of_not_gt ‹¬0 < |D ω|›)
  rw [show (4*σ^2/Level.rate)^2 = 16*σ^4/Level.rate^2 by ring]
  simpa only [← pow_mul,show (2:ℕ)*2 = 4 by decide,zero_pow two_ne_zero,mul_zero,zero_div,
    neg_zero,exp_zero,mul_one] using hi

def momentBound (σ T : ℝ) := Real.sqrt (2 * exp ((2*|T|)^2 * σ^2 / (4*Level.rate)))

theorem momentBound_pos (σ T : ℝ) : 0 < momentBound σ T := by unfold momentBound; positivity

theorem second (h : Tame P Level.rate σ X) (hσ : 0 < σ) (T : ℝ) :
    Integrable (fun ω => exp (T*X ω)^2) P ∧
      (∫ ω, exp (T*X ω)^2 ∂P) ≤ momentBound σ T ^ 2 := by
  obtain ⟨hi,hb⟩ := h.exp_abs rate_pos hσ (2*|T|)
  have he (ω : Ω) : exp (T*X ω)^2 ≤ exp (2*|T| * |X ω|) := by
    rw [sq,← exp_add,← two_mul,mul_assoc,← abs_mul]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two)
  have hj : Integrable (fun ω => exp (T*X ω)^2) P :=
    hi.mono' ((continuous_exp.comp_aestronglyMeasurable (h.measurable.const_mul T)).pow 2)
      (.of_forall fun ω => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (he ω))
  rw [momentBound,sq_sqrt (by positivity)]
  exact ⟨hj,(integral_mono hj hi he).trans hb⟩

def cost (σ ρ T : ℝ) := momentBound σ T * (4*ρ^2/Level.rate)

theorem cost_pos (σ : ℝ) (hρ : 0 < ρ) (T : ℝ) : 0 < cost σ ρ T :=
  mul_pos (momentBound_pos _ _) (div_pos (by positivity) rate_pos)

theorem weighted (hX : Tame P Level.rate σ X) (hD : Tame P Level.rate (ρ*s) D)
    (hσ : 0 < σ) (hρ : 0 < ρ) (hs : 0 < s) (T : ℝ) :
    Integrable (fun ω => exp (T*X ω) * D ω^2) P ∧
      (∫ ω, exp (T*X ω) * D ω^2 ∂P) ≤ cost σ ρ T * s^2 := by
  obtain ⟨h₁,h₂⟩ := second hX hσ T
  obtain ⟨h₃,h₄⟩ := fourth hD (mul_pos hρ hs)
  rw [cost,show momentBound σ T * (4*ρ^2/Level.rate) * s^2 =
    momentBound σ T * (4*(ρ*s)^2/Level.rate) by ring]
  exact integral_mul_le (momentBound_pos _ _) (div_pos (by positivity) rate_pos)
    (continuous_exp.comp_aestronglyMeasurable (hX.measurable.const_mul T))
    (hD.measurable.pow 2) h₁ h₃ h₂ h₄

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Shift
