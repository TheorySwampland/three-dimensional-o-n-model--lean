module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Dual.Result

/-! At logarithmic time, polynomial support costs grow at most exponentially in that time. Quadratic radii absorb any requested exponential loss. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

namespace Posterior

open MeasureTheory Filter Finset NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers posterior)
open Actual.Update.Dual (Priced reading reading_apply)
open Actual.Update.Ring (Step input span)
open Actual.Reverse (Row Test normAt lift)
open Chain.Scale.Report.Gain.Carrier (Decays)
open Meet.Reading (Hilbert)
open Real (exp)
open scoped Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m d k n M N : ℕ} {K : Channel (width m) A} {p q : Letters A}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η δ C D ρ : ℝ}

set_option maxHeartbeats 750000


open Meet.Green (discount discount_pos)

variable {L A₀ B : ℝ} {a : ℕ} {i : ℤ}

def fee (a : ℕ) (B : ℝ) := 1 + B + a*(B+1) + B

theorem size_estimate (hL : 1 ≤ L) (hCL : C ≤ L) (hB : 0 ≤ B)
    (hi : (i.natAbs:ℝ) ≤ B*L) (hn : (n:ℝ) ≤ exp (B*L)) (a : ℕ) :
    C * discount 1 i * (1+n)^a * exp (B*L) ≤ exp (fee a B * L) := by
  have h₀ : 1 ≤ exp (B*L) :=
    Real.one_le_exp (mul_nonneg hB (zero_le_one.trans hL))
  have h₁ : 2 ≤ exp L := by linarith only [hL,Real.add_one_le_exp L]
  have h₂ : 1+(n:ℝ) ≤ exp ((B+1)*L) := by
    rw [add_mul,one_mul,Real.exp_add]
    exact (add_le_add h₀ hn).trans ((mul_two _).symm.le.trans
      (mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le))
  have h₃ : C ≤ exp L := by linarith only [hCL,Real.add_one_le_exp L]
  have h₄ : discount 1 i ≤ exp (B*L) := by rw [discount,one_mul]; exact Real.exp_le_exp.mpr hi
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul h₃ h₄ (discount_pos ..).le
    (Real.exp_pos _).le) (pow_le_pow_left₀ (by positivity) h₂ a) (by positivity)
      (by positivity)) (Real.exp_pos (B*L)).le).trans_eq ?_
  rw [← Real.exp_natCast_mul,← Real.exp_add,← Real.exp_add,← Real.exp_add]
  unfold fee
  congr 1
  ring

theorem tail_estimate (hL : 1 ≤ L) (hCL : C ≤ L)
    (hi : (i.natAbs:ℝ) ≤ B*L) (hρ : 0 < ρ)
    (ha : (1+B+B+A₀)/ρ ≤ L) (hM : L^2 ≤ M) :
    C * discount 1 i * exp (-(ρ*M)) * exp (B*L) ≤ exp (-(A₀ * L)) := by
  have h₀ := (div_le_iff₀ hρ).mp ha
  have hz := mul_le_mul_of_nonneg_right h₀ (zero_le_one.trans hL)
  have hv := mul_le_mul_of_nonneg_left hM hρ.le
  have h₃ : C ≤ exp L := by linarith only [hCL,Real.add_one_le_exp L]
  have h₄ : discount 1 i ≤ exp (B*L) := by rw [discount,one_mul]; exact Real.exp_le_exp.mpr hi
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul h₃ h₄ (discount_pos ..).le (Real.exp_pos _).le) (Real.exp_pos _).le)
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith only [hz,hv]

end Posterior

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
