module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Plan.Pass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Visit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Keep all readings on the common physical sample. In particular the
primitive and the corrected tensor see the very same integer time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward.Visit

open Filter Real Set
open Critical NonGaussian MeasureTheory Stress.Fixed
open Peak Peak.Curvature
open Rigid.Special.Final (Scene Rates)
open Selection.Speed (spacing)
open Selection.Observation.Estimate.Discrete (Raw vector)
open Insertion (Frame Entries)
open Frame (Shell)
open Growth (Scales Record Layout Station Reserve)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {x : Scene hν hS hp} {z : ℕ → Sample} {s : Scales}
    {B K J C L A α : ℝ} {i : ℕ}

structure Track (x : Scene hν hS hp) (z : ℕ → Sample) (s : Scales) : Prop where
  valid : ∀ i, Sample.Valid x.sampleTest (z i)
  depth : Tendsto (Sample.depth ∘ z) atTop atTop
  slow : Tendsto (Sample.ν ∘ z) atTop (𝓝 0)
  step : ∀ i, s.deep i = atStep x.sampleTest (z i)
  small : 64*s.b ≤ x.initial.g.c

abbrev time (z : ℕ → Sample) (i : ℕ) := ((z i).j:ℝ)

abbrev scalarAt (x : Scene hν hS hp) (z : ℕ → Sample) (i : ℕ) :=
  x.initial.X (z i).L (z i).R (time z i)

abbrev vectorAt (x : Scene hν hS hp) (z : ℕ → Sample) (i : ℕ) := x.vectors (time z i)

abbrev tensorAt (x : Scene hν hS hp) (z : ℕ → Sample) (i : ℕ) := x.R.V (time z i)

abbrev current (x : Scene hν hS hp) (z : ℕ → Sample) (s : Scales) (i : ℕ) :=
  Growth.chart ν (time z i) (s.small i) (scalarAt x z i) (vectorAt x z i)

abbrev amount (x : Scene hν hS hp) (z : ℕ → Sample) (i : ℕ) :=
  Sample.size x.sampleTest (z i)

namespace Track

variable (h : Track x z s)
include h

theorem late : Tendsto (time z) atTop atTop :=
  tendsto_atTop_mono (fun i => (h.valid i).depth_le) h.depth

theorem resolution : ∀ᶠ i in atTop, 16*s.b*s.deep i ≤ time z i := by
  filter_upwards [s.large.eventually_ge_atTop 0] with i hi
  have he : s.deep i ≤ (z i).j - (z i).L := by
    rw [h.step]
    exact (min_le_right ..).trans (min_le_left ..)
  have hd := x.initial.g.rate_le ⟨x.initial.g.rate,le_rfl⟩
  have hm : 16*s.b ≤ 1 := by linarith only [s.b_pos,h.small,hd]
  exact (mul_le_of_le_one_left hi hm).trans (he.trans (sub_le_self _ (h.valid i).2.2.1))

theorem rate : ∀ᶠ i in atTop, (z i).ν ∈ Icc (0:ℝ) 1 :=
  .of_forall fun i => ⟨(h.valid i).1.1.le,(h.valid i).2.1⟩

theorem amount_le : ∀ᶠ i in atTop, amount x z i ∈ Icc (0:ℝ) (x.sampleTest.B+2) :=
  Frame.Visit.size h.valid h.depth

theorem amount_pay : Growth.Pay s.deep 0 (amount x z) := by
  have hp := (x.sampleTest.nonneg _ le_rfl).trans (x.sampleTest.bound _ le_rfl)
  refine ⟨x.sampleTest.B+2,by positivity,?_⟩
  filter_upwards [h.amount_le] with i hi
  rw [zero_mul,exp_zero,mul_one,abs_of_nonneg hi.1]
  exact hi.2

theorem eventually {Q : Sample → Prop} {η : ℝ} (he : 0 < η) (N : ℝ)
    (hh : ∀ y : Sample, Sample.Valid x.sampleTest y → N ≤ y.depth → y.ν ≤ η → Q y) :
    ∀ᶠ i in atTop, Q (z i) := by
  filter_upwards [h.depth.eventually_ge_atTop N,h.slow.eventually_le_const he] with i hd hv
  exact hh (z i) (h.valid i) hd hv

end Track

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward.Visit
end
