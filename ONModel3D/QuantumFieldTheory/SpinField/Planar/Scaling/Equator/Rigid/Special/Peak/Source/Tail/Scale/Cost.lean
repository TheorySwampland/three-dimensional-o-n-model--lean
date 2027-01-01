module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Reading.Choice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scaling only the unit correction multiplies the three insertion prices by at most the same factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource CompactSource Edge cut cut_one cut_zero cut_mem)
open Equator.Quiet.Profile.Price (Paid Hole)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed (Observable)
open Expansion (Series Schedule Segment Line affine raw adjusted weighted response)
open scoped Topology
open Stress.Fixed

open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : Frame} {B C D E K L M N R T H A q b d p a l r x u v w ε σ κ t : ℝ}
    {f g ω : Point 2 → ℝ} {z : Site} {P : Pricing F.ν B}
    {S : Schedule F.ν B}


namespace Scale

variable {s : Schedule ν B} {y : ℝ}

def stretch (s : Schedule ν B) (y : ℝ) : Schedule ν B :=
  {s with D := s.D*y}

theorem counter (s : Schedule ν B) (hy : 1 ≤ y) :
    (stretch s y).Q ≤ s.Q*y := by
  have hd := zero_le_one.trans (Equator.Quiet.Profile.Insertion.dyadicCost_ge
    (show (0:ℝ)<1 by norm_num))
  change Expansion.counter s.T s.C (s.D*y) ≤ Expansion.counter s.T s.C s.D * y
  rw [Expansion.counter,Expansion.counter,abs_mul,abs_of_nonneg (zero_le_one.trans hy),add_mul _ |s.D| y]
  exact add_le_add (le_mul_of_one_le_right (by positivity) hy) le_rfl

theorem high_nonneg (h : 0 ≤ s.C) : 0 ≤ s.high := by
  have hp := s.P.wall.pos
  have hj := Expansion.magnetic_pos s.P
  have hq : 0 ≤ s.Q := Expansion.counter_nonneg ..
  have hb := s.field
  unfold Schedule.high Expansion.budget
  positivity

theorem high (h : 0 ≤ s.C) (hy : 1 ≤ y) :
    (stretch s y).high ≤ s.high*y := by
  have hp := s.P.wall.pos
  have hj := Expansion.magnetic_pos s.P
  have hb := s.field
  change s.P.A * (64^4*s.C) + 2*B*(stretch s y).Q*Expansion.magnetic s.P ≤
    (s.P.A * (64^4*s.C) + 2*B*s.Q*Expansion.magnetic s.P)*y
  rw [add_mul]
  refine add_le_add (le_mul_of_one_le_right (by positivity) hy) ?_
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (counter s hy)
    (by positivity : 0 ≤ 2*B)) hj.le).trans_eq (by ring)

theorem full (s : Schedule ν B) (hy : 1 ≤ y) :
    (stretch s y).full ≤ s.full*y := by
  change Expansion.wallCharge s.P s.T s.C s.K s.H s.σ (stretch s y).Q ≤
    Expansion.wallCharge s.P s.T s.C s.K s.H s.σ s.Q * y
  rw [Expansion.wallCharge,Expansion.wallCharge,add_mul,mul_assoc _ s.Q]
  exact add_le_add (le_mul_of_one_le_right (by positivity) hy)
    (mul_le_mul_of_nonneg_left (counter s hy) (abs_nonneg _))

theorem fee (s : Schedule ν B) (hy : 1 ≤ y) :
    (stretch s y).fee ≤ s.fee*y := by
  have hh := add_pos s.P.opening_pos s.P.crossing_pos
  change Expansion.errorCost s.P s.T s.C s.K s.H s.σ (stretch s y).Q ≤
    Expansion.errorCost s.P s.T s.C s.K s.H s.σ s.Q * y
  rw [Expansion.errorCost,Expansion.errorCost,add_mul]
  refine add_le_add (le_mul_of_one_le_right (by unfold Expansion.change; positivity) hy) ?_
  unfold Expansion.opening
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (counter s hy)
    s.field) hh.le).trans_eq (by ring)

theorem error (s : Schedule ν B) (hy : 1 ≤ y) :
    (stretch s y).error ≤ s.error*y^2 := by
  have hn := s.separate
  have he := (stretch s y).fee_nonneg
  have hh := (stretch s y).full_nonneg
  have ha := s.fee_nonneg
  have hl := s.full_nonneg
  have hp := zero_le_one.trans hy
  calc
    _ ≤ (s.N*(s.fee*y)*(s.full*y) + s.N*(s.fee*y+s.full*y)*(s.fee*y))*s.M^2 := by
      change (s.N*(stretch s y).fee*(stretch s y).full +
        s.N*((stretch s y).fee+(stretch s y).full)*(stretch s y).fee)*s.M^2 ≤ _
      gcongr <;> first | exact fee s hy | exact full s hy
    _ = _ := by rw [Schedule.error]; ring

end Scale

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
