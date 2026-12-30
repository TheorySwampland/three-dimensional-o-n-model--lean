module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.MirrorCap.Shift.Cost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two quadratic estimates for scalar exponentials. The first is
the squared difference and the second bounds the linearization error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Shift

open Filter MeasureTheory Real
open scoped Topology

private theorem tangent (a b : ℝ) : exp a + exp a * (b-a) ≤ exp b := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (b-a)) (exp_pos a).le
  rw [← exp_add,show a + (b-a) = b by ring] at h
  linarith only [h]

theorem square (T x y : ℝ) : (exp (T*x) - exp (T*y))^2 ≤
    T^2 * (exp ((2*T)*x) * (x-y)^2 + exp ((2*T)*y) * (x-y)^2) := by
  have h (a b : ℝ) (hab : b ≤ a) :
      (exp a - exp b)^2 ≤ (exp a)^2 * (a-b)^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (sub_nonneg.mpr (exp_le_exp.mpr hab))
      (by linarith only [tangent a b]) 2
  have he (z : ℝ) : T^2 * (exp ((2*T)*z) * (x-y)^2) =
      exp (T*z)^2 * (T*x - T*y)^2 := by
    rw [sq (exp (T*z)),← exp_add,← two_mul,mul_assoc (2:ℝ)]
    ring
  rw [mul_add,he,he]
  rcases le_total (T*y) (T*x) with ht | ht
  · exact (h _ _ ht).trans (le_add_of_nonneg_right (by positivity))
  · rw [sub_sq_comm,sub_sq_comm (T*x)]
    exact (h _ _ ht).trans (le_add_of_nonneg_left (by positivity))

theorem remainder (T x y : ℝ) :
    |exp (T*x) - exp (T*y) - T * ((x-y) * exp (T*y))| ≤
      T^2 * (exp (T*x) * (x-y)^2 + exp (T*y) * (x-y)^2) := by
  have h (a b : ℝ) : exp a - exp b - (a-b)*exp b ≤
      (exp a + exp b) * (a-b)^2 := by
    have hs : exp a - exp b - (a-b)*exp b ≤ (a-b) * (exp a - exp b) := by
      linarith only [tangent a b]
    refine hs.trans ?_
    rcases le_total b a with hab | hab
    · have hk := mul_le_mul_of_nonneg_left (tangent a b) (sub_nonneg.mpr hab)
      linarith only [hk,mul_nonneg (exp_pos b).le (sq_nonneg (a-b))]
    · have hk := mul_le_mul_of_nonneg_left (tangent b a) (sub_nonneg.mpr hab)
      linarith only [hk,mul_nonneg (exp_pos a).le (sq_nonneg (a-b))]
  rw [abs_of_nonneg (by linarith only [tangent (T*y) (T*x)])]
  linarith only [h (T*x) (T*y)]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ ρ s : ℝ} {X Y : Ω → ℝ}

def errorBound (σ ρ T A : ℝ) := T^2 * (2 * cost σ ρ A)

theorem control (hX : Tame P Level.rate σ X) (hY : Tame P Level.rate σ Y)
    (hD : Tame P Level.rate (ρ*s) (fun ω => X ω-Y ω))
    (hσ : 0 < σ) (hρ : 0 < ρ) (hs : 0 < s) (T A : ℝ) (f : Ω → ℝ)
    (hf : AEStronglyMeasurable f P)
    (he : ∀ ω, |f ω| ≤ T^2 * (exp (A*X ω)*(X ω-Y ω)^2 + exp (A*Y ω)*(X ω-Y ω)^2)) :
    Integrable f P ∧ |∫ ω, f ω ∂P| ≤ errorBound σ ρ T A * s^2 := by
  obtain ⟨hi,hx⟩ := weighted hX hD hσ hρ hs A
  obtain ⟨hj,hy⟩ := weighted hY hD hσ hρ hs A
  have hk := (hi.add hj).const_mul (T^2)
  have hl := hk.mono' hf (.of_forall he)
  refine ⟨hl,(abs_integral_le_integral_abs).trans ((integral_mono hl.abs hk he).trans ?_)⟩
  rw [integral_const_mul,integral_add' hi hj,errorBound]
  exact (mul_le_mul_of_nonneg_left (add_le_add hx hy) (sq_nonneg T)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Shift
