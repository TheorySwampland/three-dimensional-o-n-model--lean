module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Wall.Quote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.End
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Optics.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Unit
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

/-! One bounded set of insertion sites admits a single price for all the actual normalized endpoint legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Wall

open MeasureTheory Real Set Stress.Fixed NonGaussian
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion
open Equator.Quiet.Profile.Price (Paid)
open Equator.Window.Ramp.Budget.Plan.Scale (leg)
open Selection.Observation.Estimate.Single (spin)

open Filter Metric
open Optics (window Whole)
open scoped Topology

variable {u : Ultrafilter ℕ} {F : ℕ → Frame} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {a x l q : ℕ → ℝ} {B C R : ℝ} {φ : ℝ → ℝ} {p L : Point 2 → ℝ}

theorem uniform (h : Cloud.Route u F ν a q x l C φ) (P : Pricing ν B) (T : Rate ν)
    (hp : ∀ i, PositiveSource (window p i) B) (hs : ContDiff ℝ 1 p)
    (hL : Continuous L) (R : ℝ) :
    ∃ M : ℝ, ∀ᶠ i in u, ∀ w, ‖(F i).position w‖ ≤ R →
      Paid ((F i).region w width) ((F i).site (window p i))
        (Cloud.leg (F i) (a i) (l i) w (window p i) L) M := by
  classical
  let good (i : ℕ) (w : Site) (M : ℝ) := Paid ((F i).region w width) ((F i).site (window p i))
    (Cloud.leg (F i) (a i) (l i) w (window p i) L) M
  by_contra hn
  let bad (i k : ℕ) := ∃ w, ‖(F i).position w‖ ≤ R ∧ ¬good i w k
  have hb (k : ℕ) : ∀ᶠ i in u, bad i k := by
    have hc : ¬∀ᶠ i in u, ∀ w, ‖(F i).position w‖ ≤ R → good i w k := fun h => hn ⟨k,h⟩
    filter_upwards [(not_eventually.mp hc).eventually] with i hi
    push Not at hi
    exact hi
  let n (i) := Nat.findGreatest (bad i) i
  let z i := if e : bad i (n i) then e.choose else 0
  have ht : Tendsto n u atTop := by
    refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [(eventually_ge_atTop k).filter_mono h.setup.large,hb k] with i hi hi'
    exact Nat.le_findGreatest hi hi'
  have hz : ∀ᶠ i in u, ‖(F i).position (z i)‖ ≤ R ∧ ¬good i (z i) (n i) := by
    filter_upwards [hb 0] with i hi
    have he : bad i (n i) := Nat.findGreatest_spec (Nat.zero_le _) hi
    rw [show z i = he.choose from dite_eq_left he]
    exact he.choose_spec
  let y i := (F i).position (z i)
  have hu : closedBall 0 R ∈ u.map y := by
    change ∀ᶠ i in u, y i ∈ closedBall 0 R
    simpa only [y,mem_closedBall,dist_zero_right] using hz.mono fun _ hi => hi.1
  obtain ⟨v,_,hv⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' (u.map y) hu
  have hy : Tendsto y u (𝓝 v) := hv
  have he := h.endpoint P T (.of_forall hp) (Optics.window_tracks h.setup.large hs.continuous v y hy)
    (w := fun _ => L) (p := z) ((hL.tendsto v).comp hy)
    (Optics.window_varies h.setup.large hs hy) (.of_forall fun _ => le_rfl) h.hole
  have hm := tendsto_exp_neg_atTop_nhds_zero.const_mul T.margin
  rw [mul_zero] at hm
  obtain ⟨j,⟨M,hM⟩,hj⟩ := (he.and (hm.eventually_le_const width_pos)).exists
  obtain ⟨i,hi,hi',hi''⟩ := (hz.and (hM.bound.and
    ((tendsto_natCast_atTop_atTop.comp ht).eventually_ge_atTop M))).exists
  exact hi.2 ((hi'.extend ((F i).region_mono _ hj)).mono hi'')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Wall
end
