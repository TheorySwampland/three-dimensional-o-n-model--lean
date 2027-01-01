module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Central.Value
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The chosen accuracy pays for the larger of two consecutive preparations. The remaining growth is polynomial in the logarithmic accuracy. -/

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

def coefficient (A P : ℝ) (m : ℕ) := 162 * (A+1)^m * P

def size (A P : ℝ) (m : ℕ) (k : ℝ) := coefficient A P m * loss (5*k) m

def fee (A P : ℝ) (m : ℕ) (k : ℝ) := 8192 * (A+1)^m * P * loss (5*k) m

def accuracy (A k : ℝ) := (A+1)*(2*k)

theorem coefficient_nonneg (hA : 1 ≤ A) (hp : 0 ≤ P) (m : ℕ) : 0 ≤ coefficient A P m := by
  have ha := zero_le_one.trans hA
  unfold coefficient
  positivity

theorem size_nonneg (hA : 1 ≤ A) (hp : 0 ≤ P) (hk : 1 ≤ k) (m : ℕ) : 0 ≤ size A P m k :=
  mul_nonneg (coefficient_nonneg hA hp m) (loss_pos (by linarith only [hk] : 1 ≤ 5*k) m).le

theorem fee_le (hA : 1 ≤ A) (hp : 0 ≤ P) (hk : 1 ≤ k) (m : ℕ) :
    27 * size A P m k ≤ fee A P m k := by
  have ha := zero_le_one.trans hA
  have hh : 0 ≤ (A+1)^m * P * loss (5*k) m :=
    mul_nonneg (by positivity) (loss_pos (by linarith only [hk]) m).le
  unfold size coefficient fee
  linarith only [hh]

theorem accuracy_ge (hA : 1 ≤ A) (hk : 1 ≤ k) : k ≤ accuracy A k := by
  unfold accuracy
  exact le_trans (by linarith only [hk] : k ≤ 2*k)
    (le_mul_of_one_le_left (by linarith only [hk]) (by linarith only [hA]))

theorem pays (hA : 1 ≤ A) (hk : 1 ≤ k) {c : ℝ} (hc : c ≤ exp (A*(k+1))) :
    exp (-accuracy A k) * c ≤ exp (-k) := by
  refine (mul_le_mul_of_nonneg_left hc (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp,accuracy]
  linarith only [hk,le_mul_of_one_le_right (zero_le_one.trans hA) hk]

theorem fit (hA : 1 ≤ A) (hp : 0 ≤ P) (hk : 1 ≤ k) (m : ℕ) :
    162 * P * loss (accuracy A k) m ≤ size A P m k := by
  have ha := zero_le_one.trans hA
  have hh := zero_le_one.trans hk
  have hu : 4 * accuracy A k ≤ (A+1) * (4 * (5*k)) := by
    unfold accuracy
    linarith only [mul_nonneg (by positivity : 0 ≤ A+1) hh]
  have hw : loss (accuracy A k) m ≤ (A+1)^m * loss (5*k) m := by
    rw [loss,loss,mul_add,← mul_pow]
    exact add_le_add (pow_le_pow_left₀ (by unfold accuracy; positivity) hu m)
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ (by linarith only [ha])))
  exact (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 162 * P)).trans_eq
    (by unfold size coefficient; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Central
end
