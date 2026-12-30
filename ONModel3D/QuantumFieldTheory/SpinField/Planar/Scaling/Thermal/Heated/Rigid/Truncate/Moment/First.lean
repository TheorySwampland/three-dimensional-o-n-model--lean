module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Moment.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Transfer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! A first absolute moment estimate with arbitrary decay order for the differenced observable. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Moment

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress Stress.Fixed Stress.Fixed.Construction Detect
open Detect (gibbsAverage freeCube prediction)
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Odd (sparse sparse_apply count count_pos count_one
  count_eq reach cell cell_inside cell_separated)
open Stress.Fixed.Construction.Displacement.Posterior (Local)
open Detect.Displacement.Posterior (normMoment normMoment_nonneg Costs)
open QFTInfra.LatticeMaximalCorrelation (shift shift_shift shift_zero shift_sub)

open Shell (mirror)

variable {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {X : Observable}
    {d r m t : ℕ}

theorem first_le (β : ℝ) (hr : 1 ≤ r) (hX : Continuous X) :
    prediction β X r ≤ normMoment β r 1 X := by
  simp only [normMoment,pow_one]
  exact Detect.prediction_le_integral hr hX.measurable
    ((IsBoundedObservable.of_continuous hX).integrable (freeCube β r))

theorem first (m : ℕ) :
    ∃ (b F : ℕ) (C : ℝ), 2 ≤ b ∧ 64*m+9 ≤ F ∧ 0 < C ∧ ∀ β ν, Row β ν →
      ∀ d r R : ℕ, 1 ≤ d → b ≤ r → 2*(F*(d*r)) ≤ R →
      ∀ X : Observable, Continuous X → DependsOn X (box r : Set Site) →
        (R:ℝ)^m * prediction β (diff d r m X) R ≤
          C * ((d*r : ℕ):ℝ)^m * normMoment β r 1 X := by
  obtain ⟨F,C,hF,hC,h⟩ := mirror_bound m
  obtain ⟨b,A,E,ha⟩ := Detect.Displacement.Posterior.costs Current.bounded_twist
  obtain ⟨D,hD,hT⟩ := Detect.transfer Current.bounded_twist (Nat.cast_nonneg m)
  have h₀ := ha NonGaussian.betaChi ⟨NonGaussian.Threshold.betaChi_pos,le_rfl⟩
  have hA := h₀.pos
  refine ⟨b,F,D*((F:ℝ)^m*(2^(1+1:ℕ))^m*A+C),h₀.lower,hF,by positivity,?_⟩
  intro β ν hν d r R hd hr hR X hX hdX
  let t := F * (d*r)
  have hr₁ : 1 ≤ r := by have := h₀.lower; omega
  have hr' := Nat.le_mul_of_pos_left r hd
  have ht₀ : 2*r ≤ t := (Nat.mul_le_mul_left _ hr').trans
    (Nat.mul_le_mul_right _ (by omega : 2 ≤ F))
  have ht : 1 ≤ t := by omega
  have hle : r+m*reach d r ≤ t :=
    (full_support hd).trans (Nat.mul_le_mul_right _ (by omega : 64*m+1 ≤ F))
  let Y := diff d r m X
  have hY : Continuous Y := diff_continuous d r m hX
  have hdY : DependsOn Y (box t : Set Site) :=
    ((diff_box hν d r m (box_of_continuous ν hX hdX)).enlarge hle).dependsOn
  have hy := (first_le β ht hY).trans
    (step_cost (ha β inferInstance) hr ht₀ hX hdX m
      (by omega : m*reach d r ≤ t) 1)
  have hm (s : ℕ) (hs : 2*t ≤ s) (_ : s ≤ R) :
      (s:ℝ)^(m:ℝ)*mirror ν Y s ≤ C * ((d*r : ℕ):ℝ)^m * normMoment β r 1 X := by
    rw [Real.rpow_natCast]
    exact (h β ν hν d r hd hr₁ X hX hdX s (by change t ≤ s; omega)).trans
      (mul_le_mul_of_nonneg_left (first_le β hr₁ hX) (by positivity))
  have hZ := normMoment_nonneg (β := β) r 1 X
  have hq := hT β ν hν t R Y _ ht hR hY hdY (by positivity :
    0 ≤ C * ((d*r : ℕ):ℝ)^m * normMoment β r 1 X) hm
  simp only [Real.rpow_natCast] at hq
  refine hq.trans ((mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hy (pow_nonneg (Nat.cast_nonneg t) m)) le_rfl)
    hD.le).trans_eq ?_)
  rw [show (t:ℝ) = F * ((d*r:ℕ):ℝ) from Nat.cast_mul ..,mul_pow]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Moment
