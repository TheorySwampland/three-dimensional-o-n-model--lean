module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Noise.Point
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single square exponential moment controls all four
normalized increments in the mixed difference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Noise

open MeasureTheory Real

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s t σ d e w x y u v : ℝ} {X Y U V : Ω → ℝ}

theorem absolute (h : Tame P rate σ X) : Tame P rate σ (fun z => |X z|) := by
  refine ⟨h.measurable.norm,?_,?_⟩
  · simp only [div_pow,sq_abs]
    simpa only [div_pow] using h.integrable
  simp only [div_pow,sq_abs]
  simpa only [div_pow] using h.bound

theorem normalized (hs : 0 < s) (h : Tame P rate (s*σ) X) :
    Tame P rate σ (fun z => |X z|/s) := by
  have hv := (absolute h).const_mul (inv_ne_zero hs.ne')
  rw [inv_mul_cancel_left₀ hs.ne'] at hv
  exact hv.congr (.of_forall fun z => (inv_mul_eq_div _ _))

structure Fits (P : Measure Ω) (σ s t : ℝ) (X Y U V : Ω → ℝ) : Prop where
  base : Tame P rate σ V
  small : Tame P rate (s*σ) (X-Y)
  thin : Tame P rate (t*σ) (Y-V)
  joint : Tame P rate ((s*t)*σ) ((X-Y)-(U-V))

theorem Fits.tame (a : Fits P σ s t X Y U V) (hs : 0 < s) (ht : 0 < t) :
    Tame P rate (2*(2*σ)) (fun z => size s t (X z) (Y z) (U z) (V z)) :=
  Tame.add rate_pos (Tame.add rate_pos (absolute a.base) (normalized hs a.small))
    (Tame.add rate_pos (normalized ht a.thin) (normalized (mul_pos hs ht) a.joint))

def cost (σ : ℝ) := 2 * sqrt (2 * exp (8^2 * (2*(2*σ))^2 / (4*rate)))

theorem cost_pos (σ : ℝ) : 0 < cost σ := by unfold cost; positivity

theorem Fits.error (a : Fits P σ s t X Y U V) (hσ : 0 < σ)
    (hs : 0 < s) (hs' : s ≤ 1) (ht : 0 < t) (ht' : t ≤ 1) :
    (∫ z, ((exp (X z)-exp (Y z))-(exp (U z)-exp (V z)))^2 ∂P) ≤
      (cost σ * (s*t))^2 := by
  obtain ⟨hi,hb⟩ := (a.tame hs ht).exp_abs rate_pos (by positivity) 8
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (hi.const_mul ((2*(s*t))^2)) (.of_forall fun _ => mixed hs hs' ht ht' _ _ _ _)).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans_eq ?_
  rw [cost,mul_pow (2*sqrt _),mul_pow 2 (sqrt _),sq_sqrt (by positivity)]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Noise
