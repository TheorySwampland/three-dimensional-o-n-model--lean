module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Random variables with a square exponential moment at a given scale. The
bounds are uniform in the scale and pass to limits, and clipping at a high
level is rapidly small. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Filter MeasureTheory Real
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {κ σ τ : ℝ} {X Y U V : Ω → ℝ}

/-- A square exponential moment at the scale σ. -/
structure Tame (P : Measure Ω) (κ σ : ℝ) (Y : Ω → ℝ) : Prop where
  measurable : AEStronglyMeasurable Y P
  integrable : Integrable (fun ω => exp (κ * (Y ω/σ)^2)) P
  bound : (∫ ω, exp (κ * (Y ω/σ)^2) ∂P) ≤ 2

/-- The product of two functions with given square bounds. -/
theorem integral_mul_le {f g : Ω → ℝ} {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hf : AEStronglyMeasurable f P) (hg : AEStronglyMeasurable g P)
    (hf₂ : Integrable (fun ω => f ω^2) P) (hg₂ : Integrable (fun ω => g ω^2) P)
    (ha : (∫ ω, f ω^2 ∂P) ≤ A^2) (hb : (∫ ω, g ω^2 ∂P) ≤ B^2) :
    Integrable (fun ω => f ω * g ω) P ∧ (∫ ω, f ω * g ω ∂P) ≤ A * B := by
  have hp (ω : Ω) : |f ω * g ω| ≤ B/(2*A) * f ω^2 + A/(2*B) * g ω^2 := by
    have h : B/(2*A) * f ω^2 + A/(2*B) * g ω^2 - |f ω| * |g ω| =
        (B * |f ω| - A * |g ω|)^2 / (2*A*B) := by
      field_simp
      rw [← sq_abs (f ω), ← sq_abs (g ω)]
      ring
    have h' : 0 ≤ (B * |f ω| - A * |g ω|)^2 / (2*A*B) := by positivity
    rw [abs_mul]
    linarith only [h,h']
  have hi := (hf₂.const_mul (B/(2*A))).add (hg₂.const_mul (A/(2*B)))
  have hj : Integrable (fun ω => f ω * g ω) P := hi.mono' (hf.mul hg) (.of_forall hp)
  refine ⟨hj,(integral_mono hj hi fun ω => (le_abs_self _).trans (hp ω)).trans ?_⟩
  change (∫ ω, B/(2*A) * f ω^2 + A/(2*B) * g ω^2 ∂P) ≤ _
  rw [integral_add (hf₂.const_mul _) (hg₂.const_mul _), integral_const_mul, integral_const_mul]
  calc _ ≤ B/(2*A) * A^2 + A/(2*B) * B^2 := by gcongr
    _ = A * B := by
      field_simp
      ring

namespace Tame

/-- Exponential moments of every order. -/
theorem exp_abs (h : Tame P κ σ Y) (hκ : 0 < κ) (hσ : 0 < σ) (r : ℝ) :
    Integrable (fun ω => exp (r * |Y ω|)) P ∧
      (∫ ω, exp (r * |Y ω|) ∂P) ≤ 2 * exp (r^2 * σ^2 / (4*κ)) := by
  have hp (ω : Ω) : exp (r * |Y ω|) ≤ exp (κ * (Y ω/σ)^2) * exp (r^2 * σ^2 / (4*κ)) := by
    rw [← exp_add, exp_le_exp]
    have he : κ * (Y ω/σ)^2 + r^2 * σ^2 / (4*κ) - r * |Y ω| =
        (2*κ*|Y ω| - r*σ^2)^2 / (4*κ*σ^2) := by
      field_simp
      rw [← sq_abs (Y ω)]
      ring
    have h' : 0 ≤ (2*κ*|Y ω| - r*σ^2)^2 / (4*κ*σ^2) := by positivity
    linarith only [he,h']
  have hm : AEStronglyMeasurable (fun ω => exp (r * |Y ω|)) P :=
    continuous_exp.comp_aestronglyMeasurable (h.measurable.norm.const_mul r)
  have hi := h.integrable.mul_const (exp (r^2 * σ^2 / (4*κ)))
  have hj : Integrable (fun ω => exp (r * |Y ω|)) P :=
    hi.mono' hm (.of_forall fun ω => (norm_of_nonneg (exp_pos _).le).trans_le (hp ω))
  refine ⟨hj,(integral_mono hj hi hp).trans ?_⟩
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right h.bound (exp_pos _).le

/-- The bound passes to pointwise limits. -/
theorem limit {Z : ℕ → Ω → ℝ} (h : ∀ n, Tame P κ σ (Z n)) (hY : AEStronglyMeasurable Y P)
    (hl : ∀ᵐ ω ∂P, Tendsto (fun n => Z n ω) atTop (𝓝 (Y ω))) : Tame P κ σ Y := by
  have hm : AEStronglyMeasurable (fun ω => exp (κ * (Y ω/σ)^2)) P :=
    continuous_exp.comp_aestronglyMeasurable (((hY.aemeasurable.div_const σ).pow_const 2).const_mul κ
      |>.aestronglyMeasurable)
  have hf := lintegral_liminf_le' (μ := P) (u := atTop)
    (f := fun n ω => ENNReal.ofReal (exp (κ * (Z n ω/σ)^2)))
    (fun n => (h n).integrable.aestronglyMeasurable.aemeasurable.ennreal_ofReal)
  have hb : (∫⁻ ω, ENNReal.ofReal (exp (κ * (Y ω/σ)^2)) ∂P) ≤ ENNReal.ofReal 2 := by
    refine (lintegral_congr_ae ?_).le.trans (hf.trans (liminf_le_of_frequently_le'
      (.of_forall fun n => ?_)))
    · filter_upwards [hl] with ω hω
      have hc : Continuous fun y : ℝ => ENNReal.ofReal (exp (κ * (y/σ)^2)) :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
      exact ((hc.tendsto _).comp hω).liminf_eq.symm
    · rw [← ofReal_integral_eq_lintegral_ofReal (h n).integrable (.of_forall fun _ => (exp_pos _).le)]
      exact ENNReal.ofReal_le_ofReal (h n).bound
  have hi : Integrable (fun ω => exp (κ * (Y ω/σ)^2)) P := by
    refine ⟨hm,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ => (exp_pos _).le)]
    exact hb.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hY,hi,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => (exp_pos _).le)] at hb
  exact (ENNReal.ofReal_le_ofReal_iff zero_le_two).mp hb

theorem mono (h : Tame P κ σ Y) (hκ : 0 < κ) (hσ : 0 < σ) (hτ : σ ≤ τ) : Tame P κ τ Y := by
  have hp (ω : Ω) : exp (κ * (Y ω/τ)^2) ≤ exp (κ * (Y ω/σ)^2) := by
    rw [exp_le_exp, div_pow, div_pow]
    gcongr
  have hm : AEStronglyMeasurable (fun ω => exp (κ * (Y ω/τ)^2)) P :=
    continuous_exp.comp_aestronglyMeasurable (((h.measurable.aemeasurable.div_const τ).pow_const 2).const_mul κ
      |>.aestronglyMeasurable)
  have hi : Integrable (fun ω => exp (κ * (Y ω/τ)^2)) P :=
    h.integrable.mono' hm (.of_forall fun ω => (norm_of_nonneg (exp_pos _).le).trans_le (hp ω))
  exact ⟨h.measurable,hi,(integral_mono hi h.integrable hp).trans h.bound⟩

/-- The part above a high level has a rapidly small fourth moment. -/
theorem tail (h : Tame P κ σ Y) (hκ : 0 < κ) (hσ : 0 < σ) {l : ℝ} (hl : 0 ≤ l) {D : Ω → ℝ}
    (hD : AEStronglyMeasurable D P) (hd : ∀ ω, |D ω| ≤ if l < |Y ω| then |Y ω| else 0) :
    Integrable (fun ω => D ω^4) P ∧
      (∫ ω, D ω^4 ∂P) ≤ 16 * σ^4 / κ^2 * exp (-(κ * l^2 / (2*σ^2))) := by
  have hp (ω : Ω) : D ω^4 ≤ 8 * σ^4 / κ^2 * exp (-(κ * l^2 / (2*σ^2))) * exp (κ * (Y ω/σ)^2) := by
    have h₁ := hd ω
    split_ifs at h₁ with hy
    · let z := κ * (Y ω/σ)^2 / 2
      have hz : 0 ≤ z := by positivity
      have h₂ : z^2 ≤ 2 * exp z := by
        have := Real.pow_div_factorial_le_exp z hz 2
        norm_num at this
        linarith only [this]
      have h₃ : D ω^4 ≤ |Y ω|^4 := by
        rw [← Even.pow_abs ⟨2,rfl⟩ (D ω)]
        gcongr
      have h₄ : |Y ω|^4 = 4 * σ^4 / κ^2 * z^2 := by
        rw [Even.pow_abs ⟨2,rfl⟩ (Y ω)]
        dsimp only [z]
        field_simp
        ring
      have h₅ : exp z ≤ exp (-(κ * l^2 / (2*σ^2))) * exp (κ * (Y ω/σ)^2) := by
        rw [← exp_add, exp_le_exp]
        have hs : l^2 ≤ (Y ω)^2 := by
          rw [← sq_abs (Y ω)]
          gcongr
        have hs' : κ * l^2 / (2*σ^2) ≤ κ * (Y ω)^2 / (2*σ^2) := by gcongr
        have he : κ * (Y ω)^2 / (2*σ^2) = z := by
          dsimp only [z]
          field_simp
        have he' : κ * (Y ω/σ)^2 = 2*z := by
          dsimp only [z]
          ring
        linarith only [hs',he,he']
      calc D ω^4 ≤ 4 * σ^4 / κ^2 * z^2 := h₃.trans_eq h₄
        _ ≤ 4 * σ^4 / κ^2 * (2 * (exp (-(κ * l^2 / (2*σ^2))) * exp (κ * (Y ω/σ)^2))) := by
          gcongr
          exact h₂.trans (mul_le_mul_of_nonneg_left h₅ zero_le_two)
        _ = _ := by ring
    · rw [abs_nonpos_iff.mp h₁, zero_pow four_ne_zero]
      positivity
  have hi := h.integrable.const_mul (8 * σ^4 / κ^2 * exp (-(κ * l^2 / (2*σ^2))))
  have hj : Integrable (fun ω => D ω^4) P :=
    hi.mono' (hD.pow 4) (.of_forall fun ω => (norm_of_nonneg (by positivity)).trans_le (hp ω))
  refine ⟨hj,(integral_mono hj hi hp).trans ?_⟩
  rw [integral_const_mul]
  calc _ ≤ 8 * σ^4 / κ^2 * exp (-(κ * l^2 / (2*σ^2))) * 2 :=
        mul_le_mul_of_nonneg_left h.bound (by positivity)
    _ = _ := by ring

end Tame
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
