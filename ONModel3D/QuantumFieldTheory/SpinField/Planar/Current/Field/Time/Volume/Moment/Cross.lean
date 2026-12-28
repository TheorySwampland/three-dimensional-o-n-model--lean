module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Moment.Panel

/-! The translated endpoints form a subset of the same frame.
The cross term therefore uses a single first moment of that frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Moment

open MeasureTheory NonGaussian
open Bridge.Chain (see)
open Bridge.Chain.Adaptive (axisStep tile tiles)
open Twist.Row.Retain (Arrival)
open Twist.Row.Retain.Calm (Indexed domain state)
open Relative.Probe (frame base)
open Relative (duration duration_pos block)

variable {S : Arrival} {k i : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {ρ C : ℝ}

theorem Intact.frame_sum (u : Intact S k) (y : Site) :
    (∑ x ∈ frame S.o k, Bridge.pairResponse S.graph S.q S.a (S.P y) (S.P x)) =
      2 * (Relative.clock S.P).power (law S y) (frame S.o k) 1 := by
  let _ := u.finite y
  rw [Relative.Clock.first, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have h := Bridge.Marked.integral_time S.graph u.nonneg u.upper S.a (S.P y)
    (S.P x) (u.clean x hx)
  simp only [Relative.clock, law, Relative.family, h]
  ring

theorem Intact.cross_le (u : Intact S k) (hi : i ≤ k) :
    (∑ x ∈ box (3*2^k), ∑ y ∈ box (3*2^k),
      Bridge.pairResponse S.graph S.q S.a (S.P (y + axisStep i)) (S.P x)) ≤
      2 * Relative.row (Relative.clock S.P) (law S) (frame S.o k) 1 := by
  let D := box (3*2^k)
  let f := fun y : Site => y + axisStep i
  let F := Relative.clock S.P
  have hinj : Set.InjOn f D := fun _ _ _ _ e => add_right_cancel e
  have hsub : D.image f ⊆ frame S.o k := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact u.shifted hi hx
  rw [Finset.sum_comm]
  refine le_trans (b := 2 * ∑ t ∈ D.image f, F.power (law S t) (frame S.o k) 1) ?_
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => F.power_nonneg _ _ _)) zero_le_two)
  rw [Finset.sum_image hinj, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  change _ ≤ 2 * (Relative.clock S.P).power (law S (f y)) (frame S.o k) 1
  rw [← u.frame_sum (f y)]
  exact Finset.sum_le_sum_of_subset_of_nonneg u.inside
    (fun _ _ _ => Bridge.pairResponse_nonneg _ u.nonneg _ _ _)

theorem Panel.cross (h : Panel ν ρ 1 C S k) (u : Intact S k)
    (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (hC : 0 ≤ C) (hi : i ≤ k) :
    (∑ x ∈ box (3*2^k), ∑ y ∈ box (3*2^k),
      Bridge.pairResponse S.graph S.q S.a (S.P (y + axisStep i)) (S.P x)) ≤
      (2 * (C * ((2:ℝ)^5)^3)) * duration ν ρ k * S.row k := by
  refine (u.cross_le hi).trans ((mul_le_mul_of_nonneg_left (h.full u hν hρ hC)
    zero_le_two).trans_eq ?_)
  simp only [Nat.mul_one, pow_one, mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Moment
end
