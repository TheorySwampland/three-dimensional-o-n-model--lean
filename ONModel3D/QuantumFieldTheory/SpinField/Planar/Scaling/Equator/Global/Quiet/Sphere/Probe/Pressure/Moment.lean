module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Pressure
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Word.Linear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The moments of a unit observation under a positive source of size R
are bounded by a fixed polynomial in R after normalization. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe

open Critical Filter MeasureTheory Real
open Stress.Fixed.Construction

private theorem abs_pow_exp_le (n : ℕ) {a : ℝ} (ha : 0 < a) (x : ℝ) :
    |x|^n ≤ (1+(2/a)^n*n.factorial)*exp ((a/2)*x^2) := by
  have hs : |x|^n ≤ 1+(x^2)^n := by
    by_cases hx : |x| ≤ 1
    · exact (pow_le_one₀ (abs_nonneg _) hx).trans (le_add_of_nonneg_right (by positivity))
    · have hsq : |x| ≤ x^2 := by
        rw [← sq_abs x,pow_two]
        exact le_mul_of_one_le_left (abs_nonneg _) (le_of_not_ge hx)
      exact (pow_le_pow_left₀ (abs_nonneg _) hsq _).trans (le_add_of_nonneg_left zero_le_one)
  have hfac : 0 < (n.factorial:ℝ) := by positivity
  have hlow := (div_le_iff₀ hfac).mp (Real.pow_div_factorial_le_exp ((a/2)*x^2)
    (by positivity) n)
  have he : (2/a)*((a/2)*x^2) = x^2 := by field_simp [ha.ne']
  have hp : (x^2)^n ≤ ((2/a)^n*n.factorial)*exp ((a/2)*x^2) := calc
    _ = (2/a)^n * (((a/2)*x^2)^n) := by rw [← mul_pow,he]
    _ ≤ (2/a)^n * (exp ((a/2)*x^2)*n.factorial) :=
      mul_le_mul_of_nonneg_left hlow (by positivity)
    _ = _ := by ring
  calc
    _ ≤ 1+(x^2)^n := hs
    _ ≤ exp ((a/2)*x^2) + ((2/a)^n*n.factorial)*exp ((a/2)*x^2) :=
      add_le_add (one_le_exp (by positivity)) hp
    _ = _ := by ring

private theorem point_moment (n : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {R : ℝ}, 1 ≤ R → ∀ x y : ℝ,
      |x|^n*exp (R*y) ≤ A*(R^n*exp (R*y) + exp (a*x^2) + exp (a*y^2)) := by
  let K : ℝ := 1+(2/a)^n*n.factorial
  let A : ℝ := K+(2/a)^n
  have hK : 0 ≤ K := by unfold K; positivity
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨A,hA,fun {R} hR x y => ?_⟩
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  by_cases hx : |x| ≤ 2*R/a
  · have hp : |x|^n ≤ (2/a)^n*R^n := by
      have hh : 2*R/a = (2/a)*R := by ring
      rw [hh] at hx
      simpa only [mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hx n
    calc
      _ ≤ ((2/a)^n*R^n)*exp (R*y) := mul_le_mul_of_nonneg_right hp (exp_pos _).le
      _ = (2/a)^n*(R^n*exp (R*y)) := by ring
      _ ≤ A*(R^n*exp (R*y)) := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((le_add_of_nonneg_right (exp_pos _).le).trans (le_add_of_nonneg_right (exp_pos _).le)) hA
  · have hb : R ≤ (a/2)*|x| := by
      have h := (div_le_iff₀ ha).mp (le_of_not_ge hx)
      nlinarith only [h]
    have hy : R*y ≤ (a/4)*(x^2+y^2) := calc
      R*y ≤ R*|y| := mul_le_mul_of_nonneg_left (le_abs_self _) hR0.le
      _ ≤ ((a/2)*|x|)*|y| := mul_le_mul_of_nonneg_right hb (abs_nonneg _)
      _ ≤ _ := by
        have hxy := sq_nonneg (|x|-|y|)
        have hh : 2*(|x| * |y|) ≤ x^2+y^2 := by
          nlinarith only [hxy,sq_abs x,sq_abs y]
        linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ a/4 by positivity)]
    have he : exp ((a/2)*x^2 + R*y) ≤ exp (a*x^2)+exp (a*y^2) := by
      rcases le_total (x^2) (y^2) with h | h
      · refine le_add_of_nonneg_of_le (exp_pos _).le (exp_le_exp.mpr ?_)
        linarith only [hy,mul_le_mul_of_nonneg_left h (show 0 ≤ 3*a/4 by positivity),
          mul_nonneg ha.le (sq_nonneg y)]
      · refine le_add_of_le_of_nonneg (exp_le_exp.mpr ?_) (exp_pos _).le
        linarith only [hy,mul_le_mul_of_nonneg_left h (show 0 ≤ a/4 by positivity)]
    calc
      _ ≤ (K*exp ((a/2)*x^2))*exp (R*y) :=
        mul_le_mul_of_nonneg_right (abs_pow_exp_le n ha x) (exp_pos _).le
      _ = K*exp ((a/2)*x^2+R*y) := by rw [exp_add,mul_assoc]
      _ ≤ K*(exp (a*x^2)+exp (a*y^2)) := mul_le_mul_of_nonneg_left he hK
      _ ≤ _ := by
        rw [add_assoc]
        exact mul_le_mul (le_add_of_nonneg_right (show 0 ≤ (2/a)^n by positivity))
          (le_add_of_nonneg_left (show 0 ≤ R^n*exp (R*y) by positivity)) (by positivity) hA

theorem tilted_moment (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Q : FieldLaw 2} {q f : RealTest} {R : ℝ},
      FirstZero.RegularLaw Q → Collision.Window q → Collision.Window f →
      (Collision.moment Q [q] [q]).re ≤ R^2 → (Collision.moment Q [f] [f]).re ≤ 1 →
      1 ≤ R → 1 ≤ partition Q q →
      Integrable (fun ω => |field f ω|^n * exp (field q ω)) Q.toMeasure ∧
      (∫ ω, |field f ω|^n * exp (field q ω) ∂Q.toMeasure) ≤ C*R^n*partition Q q := by
  let a := Signal.rate 1
  have ha : 0 < a := Signal.rate_pos 1
  obtain ⟨A,hA,h⟩ := point_moment n ha
  refine ⟨5*A, by positivity,fun {Q q f R} hr hq hf hq₂ hf₂ hR hZ => ?_⟩
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  let p := R⁻¹ • q
  have hp : Collision.Window p := by
    refine ⟨hq.1.smul_left,fun x => ?_⟩
    simp only [p,smul_apply,smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hR0.le) (hq.2 x)
  have hp₂ : (Collision.moment Q [p] [p]).re ≤ 1 := calc
    _ = (R⁻¹)^2 * (Collision.moment Q [q] [q]).re := by
      simp only [p,Collision.moment_smul_left,Collision.moment_smul_right,Complex.re_ofReal_mul]
      ring
    _ ≤ (R⁻¹)^2 * R^2 := mul_le_mul_of_nonneg_left hq₂ (sq_nonneg _)
    _ = 1 := by rw [← mul_pow,inv_mul_cancel₀ hR0.ne',one_pow]
  have hread (ω : Field 2) : R*field p ω = field q ω := by
    dsimp only [p]
    rw [field_smul,← mul_assoc,mul_inv_cancel₀ hR0.ne',one_mul]
  have hx := Stress.Shear.Net.Law.controlled_window hr hf zero_le_one hf₂ 0
  have hy := Stress.Shear.Net.Law.controlled_window hr hp zero_le_one hp₂ 0
  have hz : Integrable (fun ω => exp (field q ω)) Q.toMeasure := by
    simpa only [one_mul] using (field_gaussian hr hq (sq_nonneg R) hq₂ 1).1
  let E (ω : Field 2) :=
    A*(R^n*exp (field q ω) + exp (a*(field f ω)^2) + exp (a*(field p ω)^2))
  have hE : Integrable E Q.toMeasure := ((hz.const_mul (R^n)).add hx.integrable_exp
    |>.add hy.integrable_exp).const_mul A
  have hb (ω : Field 2) : |field f ω|^n * exp (field q ω) ≤ E ω := by
    simpa only [E,hread] using h hR (field f ω) (field p ω)
  have hc := ((continuous_field f).abs.pow n).mul (continuous_field q).rexp
  have hi : Integrable (fun ω => |field f ω|^n * exp (field q ω)) Q.toMeasure :=
    hE.mono_nonneg hc.aestronglyMeasurable
      (.of_forall fun _ => mul_nonneg (pow_nonneg (abs_nonneg _) _) (exp_pos _).le) (.of_forall hb)
  refine ⟨hi,(integral_mono hi hE hb).trans ?_⟩
  have hb' : 1 ≤ R^n*partition Q q := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hR) hZ
  have h₁ : (∫ ω, exp (a*(field f ω)^2) ∂Q.toMeasure) ≤ 2 :=
    hx.exp.trans (by norm_num)
  have h₂ : (∫ ω, exp (a*(field p ω)^2) ∂Q.toMeasure) ≤ 2 :=
    hy.exp.trans (by norm_num)
  calc
    _ = A*(R^n*partition Q q + (∫ ω, exp (a*(field f ω)^2) ∂Q.toMeasure) +
        (∫ ω, exp (a*(field p ω)^2) ∂Q.toMeasure)) := by
      unfold E
      rw [integral_const_mul]
      congr 1
      exact (integral_add ((hz.const_mul (R^n)).add hx.integrable_exp) hy.integrable_exp).trans
        (congrArg (· + _) ((integral_add (hz.const_mul (R^n)) hx.integrable_exp).trans
          (congrArg (· + _) (integral_const_mul _ _))))
    _ ≤ A*(R^n*partition Q q + 2 + 2) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl h₁) h₂) hA
    _ ≤ 5*A*R^n*partition Q q := by
      calc
        _ ≤ A*(5*(R^n*partition Q q)) :=
          mul_le_mul_of_nonneg_left (by linarith only [hb']) hA
        _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe
