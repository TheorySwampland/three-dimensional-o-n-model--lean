module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Wedge.Right.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On a finite interval the nonnegative force is monotone. Each
doubling costs at most the force at the initial radius times that
radius. This is the unweighted integral used in the angular work. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Wedge.Right

open MeasureTheory Real Filter Set StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot.Step.Jump.Flat
open Reverse.Bootstrap
open NonGaussian (betaChi)
open Plane (entropy)

variable {S : Finset Sweep.Site → ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {ε a b r D : ℝ}

theorem interval (hm : AntitoneOn (total S) (Ioi 0)) (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (total S) volume a b := by
  apply AntitoneOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact hm.mono fun _ hx => ha.trans_le hx.1

theorem block (hm : AntitoneOn (total S) (Ioi 0)) (hr : 0 < r)
    (n : ℕ) (h : ∀ x ∈ Icc r (r*2^n), x * total S x ≤ D) :
    (∫ x in r..r*2^n, total S x) ≤ (n:ℝ)*D := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ha : r ≤ r*2^n := le_mul_of_one_le_right hr.le (one_le_pow₀ one_le_two)
    have hp := hr.trans_le ha
    have hb : r*2^n ≤ r*2^(n+1) := by
      rw [pow_succ, ← mul_assoc]
      exact le_mul_of_one_le_right hp.le one_le_two
    rw [← intervalIntegral.integral_add_adjacent_intervals (interval hm hr ha)
      (interval hm hp hb),Nat.cast_succ,add_mul,one_mul]
    refine add_le_add (ih fun x hx => h x ⟨hx.1,hx.2.trans hb⟩) ?_
    have hi := intervalIntegral.integral_mono_on hb (interval hm hp hb)
      (intervalIntegrable_const (c := total S (r*2^n)))
      fun _ hx => hm hp (hp.trans_le hx.1) hx.1
    rw [intervalIntegral.integral_const,smul_eq_mul,show r*2^(n+1)-r*2^n = r*2^n by
      rw [pow_succ];ring] at hi
    exact hi.trans (h _ ⟨ha,hb⟩)

theorem series (hν : IsFreeBoundaryState betaChi ν) (hε : 0 < ε) :
    ∃ C ≥ (0:ℝ), ∀ r > (0:ℝ), ∀ n : ℕ,
      (∫ x in r..r*2^n, total (entropy ν) x) ≤
        n * (C + ε * future (budget (entropy ν)) (r*2^n)) := by
  have hs := Plane.strip hν
  obtain ⟨he,hf,⟨_,hk,hh⟩,_⟩ := Envelope.inputs hν
  obtain ⟨_,_,hm⟩ := Envelope.budget_info hs he hk hh
  obtain ⟨A,hA,ha⟩ := weighted hν hε
  refine ⟨A,hA,fun r hr n => block (order hs hf he hk hh) hr n ?_⟩
  intro x hx
  have hx' := hr.trans_le hx.1
  exact (ha x hx').trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (hm hx' (hx'.trans_le hx.2) hx.2) hε.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Wedge.Right
