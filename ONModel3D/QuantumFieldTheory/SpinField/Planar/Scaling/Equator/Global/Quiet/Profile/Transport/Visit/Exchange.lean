module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Visit.Track
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Cost.Visit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The pair estimate and the signed first moment use the same shell as
the short-distance transfers. The polar path stays inside the original time visit. -/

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
theorem exchange (Λ : Shell ν B x.initial.g) :
    ∃ K > (0:ℝ), ∀ᶠ i in atTop,
      (current x z s i).NearExchange Λ (s.deep i) (amount x z i) (s.small i) K s.e := by
  have hs : x.sampleTest.β + x.sampleTest.β < x.R.ξ := x.initial.space
  have hw : 16*s.b ≤ x.initial.g.c := by linarith only [h.small,s.b_pos]
  obtain ⟨K,hK,ε,hε,N,hh⟩ := Frame.Visit.exchange (E := x.sampleTest) hν
    x.R.hk x.R.rotation x.R.planes x.R.params x.R.fast x.R.small x.R.gain
    (zero_lt_one.trans_le (x.R.cost 2)) (x.R.all 2) x.R.reading.table x.R.window
    hs x.initial.family inter_subset_right Λ s.b_pos hw s.positive
  refine ⟨K,hK,?_⟩
  filter_upwards [h.depth.eventually_ge_atTop N,h.slow.eventually_le_const hε] with i hd hv
  have he : s.small i = exp (-(s.b*atStep x.sampleTest (z i))) := by rw [Scales.small,h.step]
  unfold current
  rw [h.step,he]
  exact hh (z i) (h.valid i) hd hv

set_option maxHeartbeats 900000 in
theorem pairs (Λ : Shell ν B x.initial.g) :
    ∀ᶠ i in atTop,
      (∃ C L, (current x z s i).PairWindow Λ (s.deep i) (amount x z i) (z i).ν
        (s.small i) C s.e L) ∧
      x.initial.τ ≤ time z i + log (128*s.gate i) ∧
      ∀ y ∈ Icc (time z i + log (128*s.gate i)) (time z i + log (s.hole i/64)),
        Rigid.Special.Final.series ν S p y ∈ x.initial.U := by
  have hs : x.sampleTest.β + x.sampleTest.β < x.R.ξ := x.initial.space
  have hw : 16*s.b ≤ x.initial.g.c := by linarith only [h.small,s.b_pos]
  obtain ⟨C,_,ε,hε,N,hh⟩ := Frame.Visit.pair_window (E := x.sampleTest) hν
    x.R.hk x.R.rotation x.R.planes x.R.params x.R.fast x.R.small x.R.gain
    (zero_lt_one.trans_le (x.R.cost 2)) (x.R.all 2) x.R.reading.table x.R.window
    hs x.initial.family inter_subset_right Λ s.b_pos hw s.positive
  filter_upwards [h.depth.eventually_ge_atTop N,h.slow.eventually_le_const hε,
    s.smallest 128 (by norm_num),s.hole_rate.small s.large (neg_lt_zero.mpr s.q_pos)
      (by norm_num : (0:ℝ)<64)] with i hd hv ht hu
  have he : s.small i = exp (-(s.b*atStep x.sampleTest (z i))) := by rw [Scales.small,h.step]
  obtain ⟨hw',hL,hy⟩ := hh (z i) (h.valid i) hd hv
  have h₁ : (z i).L ≤ time z i + log (128*s.gate i) := by
    have hm : exp ((z i).L-time z i) ≤ s.small i := hw'.initial.trans_eq he.symm
    have hp := log_le_log (exp_pos _) (hm.trans ht)
    rw [log_exp] at hp
    linarith only [hp]
  have h₂ : time z i + log (s.hole i/64) ≤ time z i :=
    add_le_of_nonpos_right (log_nonpos (div_nonneg (s.hole_rate.positive i).le (by norm_num))
      ((div_le_one (by norm_num)).mpr hu))
  refine ⟨⟨C,(z i).L,?_⟩,hL.trans h₁,fun y hm => hy y ⟨h₁.trans hm.1,hm.2.trans h₂⟩⟩
  unfold current
  rw [h.step,he]
  exact hw'

end Track

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward.Visit
end
