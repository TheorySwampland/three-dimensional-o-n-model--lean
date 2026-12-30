module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward.Geometry.Face

/-! The inner update keeps the entire remote observation fixed.
Its exterior rim, the remaining local sites and the known ring
are contained in the record used in testing the prediction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward

open Filter MeasureTheory
open Wall (Pair vacuum)
open Wall.Separation Wall.Separation.Patch
open Critical Uniqueness StatisticalMechanics PhaseDiagram
open Recovery (location)
open QFTInfra.Foundation
open Metric (ball closedBall)
open Turn (center level localBoxAt local_iff center_distance box_small size_limit level_limit)
open Selection.Network.Eliminate.Origin.Outside (turn turn_apply)
open scoped Classical Topology

namespace Region

variable {ν : ProbabilityMeasure Patch.Spin} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {t w s r v d : ℝ}
    {h : Realizes ν S p u Q} {n : ℕ} {x : Site}

def localSet (h : Realizes ν S p u Q) (t w s : ℝ) (n : ℕ) :=
  (record t u w n : Set Site) ∪ Turn.bandAt h t w s n

theorem table (h : Realizes ν S p u Q) (ht : 0 < t) (hw : 0 < w) (hgap : 16*w < t)
    (hi : Turn.insideRadius w s < w) (ho : 5*w/2 < Turn.outsideRadius w s) :
    ∀ᶠ n in atTop, Layout (chamber t u w n) (Turn.face h t w s n) (Turn.remote h t w n)
      (Turn.bandAt h t w s n) (localSet h t w s n) := by
  filter_upwards [outside h ht (by positivity : 0 < 3*w/4) (by linarith : 3*w/4 < w),
    core_record h hw ht,covered h t hw,far h hw hgap ho] with n ha hb hc hd
  refine ⟨(Turn.layers h t hi (by linarith : w < Turn.outsideRadius w s) n).outside,
    fun x hx hI => ?_,(Finset.coe_subset.mpr hc).trans Set.subset_union_left,?_⟩
  · have hv : dist (location (Window.mesh h n) x) (center t) < w := Metric.mem_ball.mp (ha hI)
    by_cases hk : x ∈ Turn.bandAt h t w s n
    · exact hv.not_ge (band_far hk)
    exact hv.not_ge ((show w ≤ 5*w/2 by linarith).trans (hd x ⟨hx,hk⟩))
  intro x hx
  by_cases he : x ∈ Turn.core h t w n
  · exact .inl (hb he)
  exact .inr ⟨hx.1,he⟩

theorem observed (h : Realizes ν S p u Q) (t : ℝ)
    (hi : Turn.insideRadius w s < w) (ho : w < Turn.outsideRadius w s) (n : ℕ) :
    Turn.extended t u n ⊆ Turn.face h t w s n ∪ distant h t w s n := by
  rw [(Turn.layers h t hi ho n).table]
  rintro x (hx | hx)
  · exact .inl hx
  by_cases hk : x ∈ Turn.bandAt h t w s n
  · exact .inl hk.1
  exact .inr ⟨hx,hk⟩

theorem interior (h : Realizes ν S p u Q) (hw : 0 < w) (ht : 0 < t) :
    ∀ᶠ n in atTop, Collar.table h (ball (center t) (w/2)) n ⊆ (chamber t u w n : Set Site) := by
  filter_upwards [inside h ht (by positivity : 0 < 3*w/4) (by linarith : w/2 < 3*w/4)] with n hn
  exact (Set.preimage_mono Metric.ball_subset_closedBall).trans hn

theorem rim_exterior (h : Realizes ν S p u Q) (hw : 0 < w) (ht : 0 < t) :
    ∀ᶠ n in atTop, (Wall.rim (chamber t u w n) : Set Site) ⊆
      (Collar.table h (ball (center t) (w/2)) n)ᶜ := by
  filter_upwards [interior h hw ht] with n hn x hx h'
  exact (Finset.mem_sdiff.mp hx).2 (hn h')

end Region

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward
end
