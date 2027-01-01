module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Posterior.Expense

/-! One extra exponential scale provides both the linear support margin and the quadratic lower radius. -/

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


def radius (B L : ℝ) := ⌊exp ((B+1)*L)⌋₊

theorem enough {l : Filter ℕ} {L : ℕ → ℝ} (hL : Tendsto L l atTop)
    {B : ℝ} (hB : 0 ≤ B) (P : ℕ) :
    ∀ᶠ s in l, (L s)^2 ≤ (radius B (L s) : ℝ) ∧
      ∀ n : ℕ, (n:ℝ) ≤ exp (B * L s) → n ≤ radius B (L s) ∧ P*(1+n) ≤ radius B (L s) := by
  have h₀ := (isLittleO_pow_exp_pos_mul_atTop 2
    (show (0:ℝ) < B+1 by positivity)).comp_tendsto hL
  filter_upwards [hL.eventually_ge_atTop 1,hL.eventually_ge_atTop (2*(P:ℝ)),
    h₀.bound (by norm_num : (0:ℝ) < 1/2)] with s hs hp h
  have ha : 1 ≤ exp (B * L s) :=
    Real.one_le_exp (mul_nonneg hB (zero_le_one.trans hs))
  constructor
  · change ‖L s ^ 2‖ ≤ 1/2 * ‖exp ((B+1)*L s)‖ at h
    rw [Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (Real.exp_pos _).le] at h
    have hh : 1 ≤ L s ^ 2 := one_le_pow₀ hs
    unfold radius
    linarith only [h,hh,Nat.lt_floor_add_one (exp ((B+1)*L s))]
  intro n hn
  have hv := Real.add_one_le_exp (L s)
  have ht : 2*P ≤ exp (L s) := by linarith only [hv,hp]
  unfold radius
  rw [add_mul,one_mul,Real.exp_add]
  refine ⟨Nat.le_floor (hn.trans (le_mul_of_one_le_right (Real.exp_pos _).le
    (Real.one_le_exp (zero_le_one.trans hs)))),Nat.le_floor ?_⟩
  push_cast
  rw [mul_comm (P:ℝ)]
  refine (mul_le_mul_of_nonneg_right (add_le_add ha hn) (Nat.cast_nonneg P)).trans ?_
  rw [← mul_two,mul_assoc]
  exact mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le

end Posterior

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
