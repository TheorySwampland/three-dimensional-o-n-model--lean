module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm.Coordinate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Weak.Moment

/-!
# Clock estimates on the initial arrival graph

The diagonal pair pays the width of its own dyadic scale. The double
sum pays the duration of the enclosing frame. The same frame mass
normalizes both bounds and the continuous majorant for nearby marks.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Moment

open MeasureTheory NonGaussian
open Bridge.Chain (see)
open Bridge.Chain.Adaptive (axisStep)
open Twist.Row.Label (clock)
open Twist.Row.Retain (Arrival)
open Relative.Probe (frame)
open Relative (duration)

structure Bounds (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ : ℝ) (m : ℕ)
    (C : ℝ) (S : Arrival) (k : ℕ) : Prop where
  diagonal : ∀ i ≤ k, (∑ x ∈ box (3*2^k),
    Bridge.pairResponse S.graph S.q S.a (S.P (x + axisStep i)) (S.P x)) ≤
      C * NearLeg.width ν ρ i * S.row k
  cross : ∀ i ≤ k, (∑ x ∈ box (3*2^k), ∑ y ∈ box (3*2^k),
    Bridge.pairResponse S.graph S.q S.a (S.P (y + axisStep i)) (S.P x)) ≤
      C * duration ν ρ k * S.row k
  first : (∑ b ∈ box (3*2^k), see S.graph S.q S.a (S.P b)
    (clock S.q (box (3*2^k)) S.P)) ≤ C * duration ν ρ k * S.row k
  second : (∑ b ∈ box (3*2^k), see S.graph S.q S.a (S.P b)
    (fun r => clock S.q (box (3*2^k)) S.P r ^ 2)) ≤ C * duration ν ρ k ^ 2 * S.row k
  near : ∀ i ≤ k, ∃ H : (S.I → ℝ) → ℝ, Local S.q (box (3*2^k)) S.P (2^i) H ∧
    (∑ b ∈ box (3*2^k), see S.graph S.q S.a (S.P b) H) ≤
      C * ((2:ℝ)^k/2^i)^(3/(m:ℝ)) * duration ν ρ i * S.row k

def Estimate (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ : ℝ) (m : ℕ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ k : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ S : Arrival, 0 ≤ S.q → S.q ≤ 1 →
    Twist.Row.Retain.Calm.Indexed S → frame S.o k ⊆ Twist.Row.Retain.Calm.domain S →
    (∀ x ∈ frame S.o k, S.q (S.P x) = 1) →
    Twist.Row.Retain.Weak.Interior ν (Twist.Row.Retain.Calm.state S S.q) (frame S.o k) δ →
    S.o = 0 → Bounds ν ρ m C S k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Moment
end
