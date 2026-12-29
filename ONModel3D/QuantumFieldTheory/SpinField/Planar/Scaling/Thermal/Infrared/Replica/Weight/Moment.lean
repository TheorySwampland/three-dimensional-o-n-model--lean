module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Weight.Four
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Origin.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Polynomial

/-! Factor a four-cosine expectation into four signed
moments. Each of these uses the very same labelled price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Weight

open Finset

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Length.Return (Active)
open Matching (charge)
open NonGaussian (twoPoint)
open NonGaussian.Dipole (corr corr_inv)
variable {ν : Collision.State} {z D C B : ℝ} {P Q : XY.Charge Site}
    {S T : Set Site} {n m : ℕ}

open MeasureTheory
variable {P' Q' : XY.Charge Site}

def expectation (ν : Collision.State) : Observable →ₗ[ℝ] ℝ :=
  Dose.Neutral.Replica.mean ν.toMeasure

theorem expect_cos (ν : Collision.State) (P : XY.Charge Site) :
    expectation ν (cosine P) = corr ν P := rfl

theorem expect_two (ν : Collision.State) (P Q : XY.Charge Site) :
    expectation ν (cosine P * cosine Q) =
      (corr ν (P*Q) + corr ν (P/Q))/2 :=
  congrFun (reads_pair ν P) Q

theorem double_true (P Q : XY.Charge Site) : double P Q true = P / Q :=
  (div_eq_mul_inv P Q).symm

theorem double_false (P Q : XY.Charge Site) : double P Q false = P * Q := rfl

theorem pair (hν : Active ν) (hz : 0 ≤ z) (hd : 1 ≤ D)
    (hf : Apart ν z D S T) (hP : Price ν z D S P n B) (hQ : Price ν z D T Q m C) :
    z^(n+m) * expectation ν (cosine P * cosine Q) ≤ rate (n+m) D * (B*C) := by
  rw [expect_two]
  have h₁ := (hP.mul hQ hν hd hf).bound hν hz hd
  have h₂ := (hP.mul hQ.inv hν hd hf).bound hν hz hd
  rw [div_eq_mul_inv P Q]
  linarith only [h₁,h₂]

theorem moment (hν : Active ν) (hz : 0 ≤ z) (hd : 1 ≤ D) (hf : Apart ν z D S T)
    (hP : ∀ b, Price ν z D S (double P P' b) n B)
    (hQ : ∀ b, Price ν z D T (double Q Q' b) m C) :
    z^(n+m) * expectation ν ((cosine P * cosine Q) * (cosine P' * cosine Q')) ≤
      rate (n+m) D * (B*C) := by
  rw [mul_mul_mul_comm,cosine_mul P P',cosine_mul Q Q',
    smul_mul_assoc,mul_smul_comm,add_mul,mul_add,mul_add]
  simp only [map_smul,map_add,smul_eq_mul]
  have hh (b b') := pair hν hz hd hf (hP b) (hQ b')
  have h₁ := hh true true
  have h₂ := hh true false
  have h₃ := hh false true
  have h₄ := hh false false
  simp only [double_true,double_false] at h₁ h₂ h₃ h₄
  linarith only [h₁,h₂,h₃,h₄]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Weight
end
