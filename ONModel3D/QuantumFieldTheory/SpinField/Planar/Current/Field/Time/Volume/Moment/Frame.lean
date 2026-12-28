module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Moment.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Mark.Flow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Chart.Axis

/-! The indexed chart specifies an ordinary incoming vertex on the
same graph. The mass of its image is the full arrival row, and
terminal clock powers agree with radial occupation moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Moment

open MeasureTheory NonGaussian
open Bridge.Chain (see)
open Bridge.Chain.Adaptive (axisStep tile tiles)
open Twist.Row.Retain (Arrival)
open Twist.Row.Retain.Calm (Indexed domain)
open Relative.Probe (frame base)
open Relative (duration duration_pos block)

variable {S : Arrival} {k i : ℕ} {x : Site} {A : Finset Site}

abbrev law (S : Arrival) := Relative.family S.graph S.q S.a S.P

structure Intact (S : Arrival) (k : ℕ) : Prop where
  nonneg : 0 ≤ S.q
  upper : S.q ≤ 1
  indexed : Indexed S
  chart : frame S.o k ⊆ domain S
  clean : ∀ x ∈ frame S.o k, S.q (S.P x) = 1
  center : S.o = 0

theorem row_nonneg (S : Arrival) (k : ℕ) : 0 ≤ S.row k :=
  Finset.sum_nonneg fun _ _ => Bridge.response_nonneg ..

namespace Intact

variable (u : Intact S k)
include u

theorem right (hx : x ∈ frame S.o k) : S.loc (S.P x) = x :=
  u.indexed.right (u.chart hx)

theorem inside : box (3*2^k) ⊆ frame S.o k :=
  fun _ hx => (Chart.axis_frame u.center le_rfl hx).1

theorem shifted (hi : i ≤ k) (hx : x ∈ box (3*2^k)) : x + axisStep i ∈ frame S.o k :=
  (Chart.axis_frame u.center hi hx).2

theorem flow : Relative.Flow (Relative.clock S.P) (law S) (Twist.Row.Retain.Calm.state S S.q)
    (frame S.o k) (S.loc S.a) (Real.sqrt (S.q S.a)) :=
  Relative.flow S.graph u.nonneg u.upper S.loc (fun _ hx => u.right hx)
    (u.indexed S.a) u.clean

theorem finite (t : Site) : IsFiniteMeasure (law S t) :=
  Bridge.Marked.law_finite _ _ _ u.nonneg

theorem mass : Relative.mass (law S) (frame S.o k) = S.row k := by
  have hinj : Set.InjOn S.P (frame S.o k) := fun x hx y hy he =>
    (u.right hx).symm.trans ((congrArg S.loc he).trans (u.right hy))
  have hp : (frame S.o k).image S.P = S.panel k := by
    ext b
    rw [Finset.mem_image, Arrival.mem_panel]
    refine ⟨?_,fun hb => ⟨S.loc b,hb,u.indexed b⟩⟩
    rintro ⟨x,hx,rfl⟩
    rwa [u.right hx]
  rw [Arrival.row, ← hp, Finset.sum_image hinj, Relative.mass]
  exact Finset.sum_congr rfl fun z _ => Bridge.Marked.law_real S.graph S.a (S.P z) u.nonneg

theorem power (ha : A ⊆ frame S.o k) (b : Site) (m : ℕ) :
    see S.graph S.q S.a (S.P b) (fun r => Twist.Row.Label.clock S.q A S.P r ^ m) =
      (Relative.clock S.P).power (law S b) A m := by
  refine integral_congr_ae ?_
  filter_upwards [Bridge.Marked.law_bound S.graph S.a (S.P b) u.nonneg] with z hz
  refine congrArg (fun t : ℝ => t ^ m) (Finset.sum_congr rfl fun x hx => ?_)
  change S.q (S.P x) - z 0 (S.P x) = Bridge.Occupation.time (S.P x) z
  rw [u.clean _ (ha hx), Bridge.Occupation.time_eq hz.1 (hz.2.trans u.upper)]

theorem pair (hx : x ∈ frame S.o k) {y : Site} (hy : y ∈ frame S.o k) :
    Bridge.pairResponse S.graph S.q S.a (S.P y) (S.P x) =
      Real.sqrt (S.q S.a) * (Twist.Row.Retain.Calm.state S S.q).visit x (S.loc S.a) y :=
  Relative.visit_response S.graph (u.indexed S.a) (u.clean y hy) (u.clean x hx)

end Intact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Moment
end
