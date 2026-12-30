module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward.Geometry.Cube
import Mathlib.Tactic.FinCases

/-! Both the core and the finite ring are read on their exact
integer layer. All remaining sites are separated from a cube of
radius five halves of the core radius. -/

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

def distant (h : Realizes ν S p u Q) (t w s : ℝ) (n : ℕ) :=
  Turn.remote h t w n \ Turn.bandAt h t w s n

theorem lateral {y : Point 2} (h : dist y (center t) < r) :
    |y 0| < r ∧ |y 1| < r ∧ |y 2 - t| < r := by
  have hi (i) := (dist_le_pi_dist y (center t) i).trans_lt h
  exact ⟨by simpa [center,Real.dist_eq] using hi 0,
    by simpa [center,Real.dist_eq] using hi 1,
    by simpa [center,Real.dist_eq] using hi 2⟩

theorem member (hx : x ∈ Turn.plane t u n)
    (hd : dist (location (Window.mesh h n) x) (center t) < Turn.outsideRadius w s) :
    x ∈ Turn.face h t w s n :=
  Turn.mem_face.mpr ⟨hx,(lateral hd).1,(lateral hd).2.1⟩

theorem core_record (h : Realizes ν S p u Q) (hw : 0 < w) (ht : 0 < t) :
    ∀ᶠ n in atTop, Turn.core h t w n ⊆ (record t u w n : Set Site) := by
  filter_upwards [inside h ht (by positivity : 0 < 21*w/20) (by linarith : w < 21*w/20),
    Metric.tendsto_nhds.mp (level_limit h ht) _ hw] with n hi hl x hx
  apply hi
  change location (Window.mesh h n) x ∈ closedBall (center t) w
  rw [Metric.mem_closedBall,dist_eq_norm,pi_norm_le_iff_of_nonneg hw.le]
  have he : location (Window.mesh h n) x 2 = (Window.mesh h n).val * (level t u n : ℝ) := by
    simp [location,hx.1]
  rw [Real.dist_eq] at hl
  intro i
  fin_cases i
  · simpa [center] using hx.2.1.le
  · simpa [center] using hx.2.2.le
  simpa [center,he] using hl.le

theorem ring_finite (h : Realizes ν S p u Q) (hw : 0 < w) (ht : 0 < t)
    (ho : Turn.outsideRadius w s < 3*w) :
    ∀ᶠ n in atTop, ∃ W : Finset Site, (W : Set Site) = Turn.bandAt h t w s n := by
  filter_upwards [Turn.face_small h ht hw ho,
    inside h ht (by positivity : 0 < 4*w) (by linarith : 3*w < 4*w)] with n hn hb
  have hf : (Turn.bandAt h t w s n).Finite :=
    (siteBox t u (4*w) n).finite_toSet.subset (Set.sdiff_subset.trans (hn.trans hb))
  exact ⟨hf.toFinset,hf.coe_toFinset⟩

theorem band_far (hx : x ∈ Turn.bandAt h t w s n) :
    w ≤ dist (location (Window.mesh h n) x) (center t) := by
  refine le_of_not_gt fun he => hx.2 ?_
  exact ⟨(Turn.mem_face.mp hx.1).1,(lateral he).1,(lateral he).2.1⟩

theorem far (h : Realizes ν S p u Q) (hw : 0 < w) (ht : 16*w < t)
    (ho : 5*w/2 < Turn.outsideRadius w s) :
    ∀ᶠ n in atTop, ∀ x ∈ distant h t w s n, 5*w/2 ≤ dist (location (Window.mesh h n) x) (center t) := by
  have ht' : 0 < t := by linarith
  filter_upwards [(level_limit h ht').eventually_const_lt (show 5*w/2 < t by linarith)]
    with n hn x hx
  refine le_of_not_gt fun he => hx.2 ⟨member ?_ (he.trans ho),hx.1.2⟩
  rcases hx.1.1 with hr | hp
  · obtain ⟨_,i,hi⟩ := Turn.rim_norm h hr
    have hu : |location (Window.mesh h n) x i| = (Window.mesh h n).val * (level t u n : ℝ) := by
      change |(Window.mesh h n).val * (x i:ℝ)| = _
      rw [abs_mul,abs_of_pos (Window.mesh h n).property,← Int.cast_abs,hi,Int.cast_natCast]
    obtain ⟨h₀,h₁,h₂⟩ := lateral he
    fin_cases i
    · exact (hu.symm.trans_lt (h₀.trans hn)).false.elim
    · exact (hu.symm.trans_lt (h₁.trans hn)).false.elim
    have hp : 0 < location (Window.mesh h n) x 2 := by
      linarith only [(abs_lt.mp h₂).1,hw,ht]
    have hp' : 0 < (x 2:ℝ) := pos_of_mul_pos_right hp (Window.mesh h n).property.le
    exact (abs_of_pos (Int.cast_pos.mp hp')).symm.trans hi
  exact hp

end Region

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward
end
