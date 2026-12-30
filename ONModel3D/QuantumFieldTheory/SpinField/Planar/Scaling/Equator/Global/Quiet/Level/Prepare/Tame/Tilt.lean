module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Tame
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A change of an exponent by a variable of a smaller scale costs its
square under the tilted law. The scale of the change is measured in the
square of the scale of the exponent, so the constant is universal. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Filter MeasureTheory Real

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {κ σ τ : ℝ} {X U V : Ω → ℝ}

namespace Tame

/-- The cost of a small change of the exponent under the tilted law. -/
theorem tilt_error {r a L : ℝ} (hX : Tame P κ σ X) (hU : Tame P κ τ U) (hκ : 0 < κ) (hσ : 0 < σ)
    (hτ : 0 < τ) (hZ : 1 ≤ ∫ ω, exp (X ω) ∂P) (hr : 1 ≤ r) (ha : 0 < a) (ha' : 4*a ≤ 1)
    (hL : 2 + (σ^2 + (r*τ/a)^2) / (2*κ) ≤ r * L) :
    Integrable (fun ω => exp (X ω) * (1 - exp (-U ω))^2) P ∧
      (∫ ω, exp (X ω) * (1 - exp (-U ω))^2 ∂P) ≤ 16 * a^2 * exp L * ∫ ω, exp (X ω) ∂P := by
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  obtain ⟨hx₁,hx₂⟩ := hX.exp_abs hκ hσ 2
  obtain ⟨hu₁,hu₂⟩ := hU.exp_abs hκ hτ (2*(r/a))
  have hmX : AEStronglyMeasurable (fun ω => exp |X ω|) P :=
    continuous_exp.comp_aestronglyMeasurable hX.measurable.norm
  have hmU : AEStronglyMeasurable (fun ω => exp (r/a * |U ω|)) P :=
    continuous_exp.comp_aestronglyMeasurable (hU.measurable.norm.const_mul _)
  have hs (b y : ℝ) : exp (b * y)^2 = exp (2*b*y) := by
    rw [sq, ← exp_add]
    congr 1
    ring
  have hs' (y : ℝ) : exp y^2 = exp (2*y) := by rw [sq, ← exp_add, two_mul]
  have hexp (y : ℝ) : 2 * exp y ≤ (2 * exp (y/2))^2 := by
    rw [mul_pow, sq (exp _), ← exp_add, add_halves]
    linarith only [exp_pos y]
  obtain ⟨hp₁,hp₂⟩ := integral_mul_le (P := P) (f := fun ω => exp |X ω|)
    (g := fun ω => exp (r/a * |U ω|)) (A := 2 * exp (2^2 * σ^2 / (4*κ) / 2))
    (B := 2 * exp ((2*(r/a))^2 * τ^2 / (4*κ) / 2)) (by positivity) (by positivity) hmX hmU
    (by simpa only [hs'] using hx₁) (by simpa only [hs] using hu₁)
    (by simpa only [hs'] using hx₂.trans (hexp _))
    (by simpa only [hs] using hu₂.trans (hexp _))
  have hi : Integrable (fun ω => exp (X ω)) P := by
    refine hx₁.mono' (continuous_exp.comp_aestronglyMeasurable hX.measurable) (.of_forall fun ω => ?_)
    rw [norm_of_nonneg (exp_pos _).le, exp_le_exp]
    linarith only [le_abs_self (X ω),abs_nonneg (X ω)]
  have hq (ω : Ω) : exp (X ω) * (1 - exp (-U ω))^2 ≤
      8 * a^2 * exp L * (exp (X ω) + exp (-(r*L)) * (exp |X ω| * exp (r/a * |U ω|))) := by
    let t := |U ω| / a
    have ht : 0 ≤ t := by positivity
    have hU' : |U ω| = a * t := by
      dsimp only [t]
      field_simp
    have h₁ : (1 - exp (-U ω))^2 ≤ (|U ω| * exp |U ω|)^2 := by
      apply sq_le_sq'
      · rcases le_total 0 (U ω) with hu | hu
        · have : exp (-U ω) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hu)
          have := mul_nonneg (abs_nonneg (U ω)) (exp_pos |U ω|).le
          linarith
        · rw [abs_of_nonpos hu]
          have := add_one_le_exp (U ω)
          have h' : exp (-U ω) * exp (U ω) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
          nlinarith [exp_pos (-U ω)]
      · have h₂ := add_one_le_exp (-U ω)
        have h₃ : |U ω| ≤ |U ω| * exp |U ω| :=
          le_mul_of_one_le_right (abs_nonneg _) (one_le_exp (abs_nonneg _))
        linarith only [h₂,h₃,le_abs_self (U ω)]
    have h₂ : (|U ω| * exp |U ω|)^2 ≤ 8 * a^2 * exp t := by
      have h₃ := Real.pow_div_factorial_le_exp (t/2) (by positivity) 2
      norm_num at h₃
      have h₄ : exp |U ω|^2 ≤ exp (t/2) := by
        rw [sq, ← exp_add, exp_le_exp, hU']
        nlinarith only [mul_nonneg ht (sub_nonneg.mpr ha')]
      have h₅ : exp (t/2) * exp (t/2) = exp t := by rw [← exp_add, add_halves]
      calc (|U ω| * exp |U ω|)^2 = a^2 * t^2 * exp |U ω|^2 := by
            rw [mul_pow, hU']
            ring
        _ ≤ a^2 * (8 * exp (t/2)) * exp (t/2) := by
            gcongr
            linarith only [h₃]
        _ = _ := by rw [← h₅]; ring
    have h₃ : exp t ≤ exp L * (1 + exp (-(r*L)) * exp (r/a * |U ω|)) := by
      have he : r/a * |U ω| = r*t := by
        dsimp only [t]
        ring
      rw [he, ← exp_add]
      rcases le_total t L with hl | hl
      · exact (exp_le_exp.mpr hl).trans (le_mul_of_one_le_right (exp_pos _).le
          (le_add_of_nonneg_right (exp_pos _).le))
      · have hh : exp t ≤ exp L * exp (-(r*L) + r*t) := by
          rw [← exp_add, exp_le_exp]
          nlinarith only [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hl)]
        exact hh.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (exp_pos _).le)
    calc exp (X ω) * (1 - exp (-U ω))^2
        ≤ exp (X ω) * (8 * a^2 * (exp L * (1 + exp (-(r*L)) * exp (r/a * |U ω|)))) := by
          gcongr
          exact (h₁.trans h₂).trans (by gcongr)
      _ = 8 * a^2 * exp L * (exp (X ω) + exp (-(r*L)) * (exp (X ω) * exp (r/a * |U ω|))) := by ring
      _ ≤ _ := by
          gcongr
          exact le_abs_self _
  have hj := (hi.add (hp₁.const_mul (exp (-(r*L))))).const_mul (8 * a^2 * exp L)
  have hk : Integrable (fun ω => exp (X ω) * (1 - exp (-U ω))^2) P := by
    refine hj.mono' ((continuous_exp.comp_aestronglyMeasurable hX.measurable).mul
      ((aestronglyMeasurable_const.sub (continuous_exp.comp_aestronglyMeasurable hU.measurable.neg)).pow 2))
      (.of_forall fun ω => (norm_of_nonneg (by positivity)).trans_le (hq ω))
  refine ⟨hk,(integral_mono hk hj hq).trans ?_⟩
  change (∫ ω, 8 * a^2 * exp L * (exp (X ω) + exp (-(r*L)) * (exp |X ω| * exp (r/a * |U ω|))) ∂P) ≤ _
  rw [integral_const_mul, integral_add hi (hp₁.const_mul _), integral_const_mul]
  have hm : exp (-(r*L)) * (∫ ω, exp |X ω| * exp (r/a * |U ω|) ∂P) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hp₂ (exp_pos _).le).trans ?_
    have h4 : (4:ℝ) ≤ exp 2 := by
      have h' := Real.quadratic_le_exp_of_nonneg (x := 2) zero_le_two
      norm_num at h'
      linarith only [h']
    calc _ = 4 * exp (-(r*L) + (σ^2 + (r*τ/a)^2) / (2*κ)) := by
          rw [show -(r*L) + (σ^2 + (r*τ/a)^2) / (2*κ) =
            -(r*L) + (2^2 * σ^2 / (4*κ) / 2 + (2*(r/a))^2 * τ^2 / (4*κ) / 2) by field_simp; ring,
            exp_add, exp_add]
          ring
      _ ≤ 4 * exp (-2) := by
          gcongr
          linarith only [hL]
      _ ≤ 1 := by
          rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
          exact h4
  nlinarith only [hm,hZ,mul_pos (pow_pos ha 2) (exp_pos L)]

end Tame

/-- Two exponentials with close exponents. -/
theorem exp_sub_sq {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (hU : AEStronglyMeasurable U P)
    (hV : AEStronglyMeasurable V P) (h₁ : Integrable (fun ω => (U ω - V ω)^4) P)
    (h₁' : (∫ ω, (U ω - V ω)^4 ∂P) ≤ A^2) (h₂ : Integrable (fun ω => (exp |U ω| + exp |V ω|)^4) P)
    (h₂' : (∫ ω, (exp |U ω| + exp |V ω|)^4 ∂P) ≤ B^2) :
    Integrable (fun ω => (exp (U ω) - exp (V ω))^2) P ∧
      (∫ ω, (exp (U ω) - exp (V ω))^2 ∂P) ≤ A * B := by
  have hm : AEStronglyMeasurable (fun ω => (exp |U ω| + exp |V ω|)^2) P :=
    ((continuous_exp.comp_aestronglyMeasurable hU.norm).add
      (continuous_exp.comp_aestronglyMeasurable hV.norm)).pow 2
  obtain ⟨hi,hj⟩ := integral_mul_le (P := P) (f := fun ω => (U ω - V ω)^2)
    (g := fun ω => (exp |U ω| + exp |V ω|)^2) hA hB ((hU.sub hV).pow 2) hm
    (by simpa only [← pow_mul] using h₁) (by simpa only [← pow_mul] using h₂)
    (by simpa only [← pow_mul] using h₁') (by simpa only [← pow_mul] using h₂')
  have hp (u v : ℝ) : (exp u - exp v)^2 ≤ (u-v)^2 * (exp |u| + exp |v|)^2 := by
    rw [← mul_pow, ← sq_abs (exp u - exp v), ← sq_abs ((u-v) * _)]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [abs_mul, abs_of_pos (add_pos (exp_pos _) (exp_pos _))]
    have hw {u v : ℝ} (h : v ≤ u) : exp u - exp v ≤ (u-v) * exp u := by
      have h' := add_one_le_exp (v-u)
      have he : exp v = exp u * exp (v-u) := by rw [← exp_add]; congr 1; ring
      rw [he]
      nlinarith only [h',exp_pos u]
    rcases le_total v u with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr h)), abs_of_nonneg (sub_nonneg.mpr h)]
      refine (hw h).trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr h))
      exact (exp_le_exp.mpr (le_abs_self u)).trans (le_add_of_nonneg_right (exp_pos _).le)
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr h)), abs_sub_comm u v,
        abs_of_nonneg (sub_nonneg.mpr h)]
      refine (hw h).trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr h))
      exact (exp_le_exp.mpr (le_abs_self v)).trans (le_add_of_nonneg_left (exp_pos _).le)
  have hk : Integrable (fun ω => (exp (U ω) - exp (V ω))^2) P :=
    hi.mono' (((continuous_exp.comp_aestronglyMeasurable hU).sub
      (continuous_exp.comp_aestronglyMeasurable hV)).pow 2)
      (.of_forall fun ω => (norm_of_nonneg (sq_nonneg _)).trans_le (hp _ _))
  exact ⟨hk,(integral_mono hk hi fun ω => hp _ _).trans hj⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
