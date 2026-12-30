module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Moment.Shift

/-! Iteration costs for the difference and its complement, without a change of volume. -/

@[expose] public section
noncomputable section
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

variable {β H : ℝ} {X : Observable} {d r p s t b : ℕ}

theorem step_bound (hX : Continuous X) (m : ℕ)
    (h : ∀ x ∈ box (t + m * reach d r), normMoment β s p (shift x X) ≤ H) :
    ∀ x ∈ box t, normMoment β s p (shift x (diff d r m X)) ≤ (2^(p+1))^m * H := by
  induction m generalizing t with
  | zero => simpa only [diff,pow_zero,one_mul,zero_mul,add_zero] using h
  | succ m ih =>
    intro x hx
    rw [diff,pow_succ',mul_assoc]
    refine shift_bound (diff_continuous d r m hX) x hx (ih ?_)
    rwa [Nat.succ_mul,add_comm (m * _),← add_assoc] at h

def loss (p : ℕ) : ℕ → ℝ
  | 0 => 1
  | m+1 => 2^p * (1+2^(p+1)*loss p m)

theorem loss_pos (p m : ℕ) : 0 < loss p m := by
  induction m with
  | zero => exact zero_lt_one
  | succ m ih =>
    rw [loss]
    positivity

theorem complement_bound (hX : Continuous X) (m : ℕ) (hH : 0 ≤ H)
    (h : ∀ x ∈ box (t + m * reach d r), normMoment β s p (shift x (sparse d r X)) ≤ H) :
    ∀ x ∈ box t, normMoment β s p (shift x (X - diff d r m X)) ≤ loss p m * H := by
  induction m generalizing t with
  | zero =>
    intro x hx
    rw [diff,sub_self]
    have hz : shift x (0 : Observable) = 0 := rfl
    rw [hz,loss,one_mul]
    by_cases hp : p = 0
    · simpa only [normMoment,hp,pow_zero] using h x (by simpa using hx)
    simpa only [normMoment,Pi.zero_apply,abs_zero,zero_pow hp,integral_zero] using hH
  | succ m ih =>
    intro x hx
    have hx' := h x (Cut.box_subset (Nat.le_add_right ..) hx)
    rw [Nat.succ_mul,add_comm (m * _),← add_assoc] at h
    have hc := hX.sub (diff_continuous d r m hX)
    have ha := average_continuous d r hX
    have hu := shift_bound hc x hx (ih h)
    have hf := shift_continuous x ha
    have hg := shift_continuous x (hc.sub (average_continuous d r hc))
    rw [rest_step]
    refine (two_moment β s p hf hg (hf.add hg) (fun σ => abs_add_le _ _)).trans ?_
    rw [loss,mul_assoc (2^p : ℝ),add_mul,one_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (add_le_add hx' hu) (by positivity)

theorem step_cost {C A : ℝ} [Coupling β] (hc : Costs β b C A) (hr : b ≤ r)
    (hs : 2*r ≤ s) (hX : Continuous X) (hd : DependsOn X (box r : Set Site))
    (m : ℕ) (hm : m * reach d r ≤ s) (p : ℕ) :
    normMoment β s p (diff d r m X) ≤ (2^(p+1))^m * (C * normMoment β r p X) := by
  have hu := step_bound (β := β) (s := s) (d := d) (r := r) (t := 0) (p := p) hX m
    (fun x hx => hc.moment hr hs (Cut.box_subset (by simpa using hm : 0+m*reach d r ≤ s) hx)
      ⟨.of_continuous hX,hd⟩ p) 0 (Stress.Fixed.Construction.Displacement.origin_mem _)
  rwa [shift_zero] at hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Moment
end
