module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Visit.Track
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Rotation.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Contact.Visit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The three contact estimates are invoked at the same reference time.
The second invocation supplies only tensor entries, so its smoothing
parameter does not affect either magnetic leg. -/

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

namespace Track

variable (h : Track x z s)
include h

set_option maxHeartbeats 900000 in
theorem laws (c : Costs ν) :
    ∃ L > (0:ℝ), ∀ᶠ i in atTop, ∀ u ∈ Icc (s.small i) 1,
      Growth.Local (current x z s i) u (tensorAt x z i) L c := by
  have hs : x.sampleTest.β + x.sampleTest.β < x.R.ξ := x.initial.space
  have hb : 0 ≤ x.R.A := (zero_lt_one.trans x.R.fast).le
  have hw : 16*s.b ≤ x.initial.g.c := by linarith only [h.small,s.b_pos]
  obtain ⟨L,hL,ε,hε,N,hh⟩ := Frame.Visit.surface_laws (E := x.sampleTest) hν
    x.R.hk x.R.params hb x.R.reading.table x.R.window hs x.initial.family
    inter_subset_right s.b_pos hw c
  refine ⟨3*L,by positivity,?_⟩
  filter_upwards [h.depth.eventually_ge_atTop N,h.slow.eventually_le_const hε] with i hd hv
  intro u hu
  have he : s.small i = exp (-(s.b*atStep x.sampleTest (z i))) := by rw [Scales.small,h.step]
  rw [he] at hu
  unfold current
  rw [he]
  exact Growth.local_of_laws (hh (z i) (h.valid i) hd hv u hu)

set_option maxHeartbeats 900000 in
theorem entries (c : Costs ν) :
    ∃ J > (0:ℝ), ∀ᶠ i in atTop, Entries (exp (time z i)) (s.small i/128) J
      (Count.corrected (spacing (time z i)) (tensorAt x z i) (scalarAt x z i)) := by
  have hs : x.sampleTest.β + x.sampleTest.β < x.R.ξ := x.initial.space
  have hb : 0 ≤ x.R.A := (zero_lt_one.trans x.R.fast).le
  have hw : 16*(2*s.b) ≤ x.initial.g.c := by linarith only [h.small,s.b_pos]
  obtain ⟨J,hJ,ε,hε,N,hh⟩ := Frame.Visit.surface_laws (E := x.sampleTest) hν
    x.R.hk x.R.params hb x.R.reading.table x.R.window hs x.initial.family
    inter_subset_right (mul_pos two_pos s.b_pos) hw c
  refine ⟨J,hJ,?_⟩
  have ht := (Growth.negative s.deep (2*s.b)).sooner
    (s.small_rate.div_const (by norm_num : (0:ℝ)<128)) s.large (by linarith only [s.b_pos])
  filter_upwards [h.depth.eventually_ge_atTop N,h.slow.eventually_le_const hε,ht,
    s.small_rate.small s.large (neg_lt_zero.mpr s.b_pos) one_pos] with i hd hv hl hu
  rw [h.step] at hl
  exact (hh (z i) (h.valid i) hd hv (s.small i/128)
    ⟨hl,by linarith only [hu]⟩).entries

set_option maxHeartbeats 900000 in
theorem move :
    ∃ K > (0:ℝ), ∀ᶠ i in atTop, TranslatesPoint (current x z s i) (s.small i)
      (K*exp (-(x.initial.g.c*s.deep i/2))) := by
  have hs : x.sampleTest.β + x.sampleTest.β < x.R.ξ := x.initial.space
  have hw : 16*s.b ≤ x.initial.g.c := by linarith only [h.small,s.b_pos]
  obtain ⟨K,hK,ε,hε,N,hh⟩ := Frame.Visit.translate_point (E := x.sampleTest) hν
    x.R.hk x.R.params x.R.fast x.R.small x.R.uniform x.R.root x.R.rotation x.R.planes
    x.R.gain (zero_lt_one.trans_le (x.R.cost 1)) (x.R.all 1) x.R.cpos x.R.Cpos
    x.R.reverse x.R.moment x.R.reading.table x.R.window hs x.initial.family
    inter_subset_right s.b_pos hw
  refine ⟨K,hK,?_⟩
  filter_upwards [h.depth.eventually_ge_atTop N,h.slow.eventually_le_const hε,
    s.small_rate.small s.large (neg_lt_zero.mpr s.b_pos) one_pos] with i hd hv hu
  have he : s.small i = exp (-(s.b*atStep x.sampleTest (z i))) := by rw [Scales.small,h.step]
  unfold current
  rw [h.step,he]
  rw [he] at hu
  intro y n hy hn j
  exact hh (z i) (h.valid i) hd hv _ ⟨le_rfl,hu⟩ hy hn j

end Track

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward.Visit
end
