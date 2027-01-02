module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Central.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Smear.Decay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At accuracy L² a one-mesh price growing exponentially in L leaves a cost of the same exponential order times a fixed polynomial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Central

open Filter Real UniqueCFT.Modular
open Refined.Blend (loss loss_pos Affine Polynomial)
open Cap.Local (response)
open Complex (I)
open scoped Topology InnerProductSpace ComplexConjugate

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω x z y : H} {F : H → ℝ} {A P k : ℝ} {m : ℕ}
    {Y W : H →L[ℂ] H}

variable {D E L : ℝ}

def constant (A : ℝ) (m : ℕ) := 8192 * (A+1)^m * ((20:ℝ)^m + m.factorial)

def budget (A D E : ℝ) (m : ℕ) (L : ℝ) := exp (D*L+(E+constant A m)) * (1+L)^(2*m)

theorem budget_nonneg (A D E : ℝ) (m : ℕ) (L : ℝ) : 0 ≤ budget A D E m L := by
  rw [budget,pow_mul]
  positivity

theorem polynomial (hL : 0 ≤ L) (m : ℕ) :
    loss (5*L^2) m ≤ ((20:ℝ)^m + m.factorial) * (1+L)^(2*m) := by
  rw [loss,add_mul,pow_mul,← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (by positivity) (by nlinarith only [hL]) m)
    (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (one_le_pow₀ (le_add_of_nonneg_right hL))))

theorem fee_bound (hA : 1 ≤ A) (hP : 0 ≤ P) (hL : 0 ≤ L) (hp : P ≤ exp (D*L+E)) (m : ℕ) :
    fee A P m (L^2) ≤ budget A D E m L := by
  have ha := zero_le_one.trans hA
  have hc : 0 ≤ constant A m := by unfold constant; positivity
  have he : constant A m ≤ exp (constant A m) :=
    by linarith only [add_one_le_exp (constant A m)]
  unfold fee budget
  refine (mul_le_mul_of_nonneg_left (polynomial hL m)
    (by positivity : 0 ≤ 8192 * (A+1)^m * P)).trans ?_
  rw [← add_assoc,exp_add (D*L+E)]
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul hp he hc (exp_pos _).le)
    (by positivity : 0 ≤ (1+L)^(2*m))
  exact le_trans (le_of_eq (by unfold constant; ring)) hh

theorem large (m : ℕ) :
    ∀ᶠ L : ℝ in atTop, 0 ≤ L ∧ 4 ≤ L^2 ∧ 2*(m:ℝ) ≤ L^2 := by
  filter_upwards [eventually_ge_atTop (4:ℝ),eventually_ge_atTop (2*(m:ℝ))] with L hL hm
  have hh : L ≤ L^2 := by nlinarith only [hL]
  exact ⟨by linarith only [hL],hL.trans hh,hm.trans hh⟩

theorem negligible (A D E : ℝ) (m : ℕ) :
    Tendsto (fun L => budget A D E m L * exp (-(3/4)*L^2)) atTop (𝓝 0) :=
  Smear.negligible_nat (by norm_num) D (E+constant A m) (2*m)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Central
end
