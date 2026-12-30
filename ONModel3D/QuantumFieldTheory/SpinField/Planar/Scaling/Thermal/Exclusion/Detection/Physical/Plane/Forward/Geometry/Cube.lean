module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward.Screen.Physical

/-! Moving integer cubes about a plane. We use one cube for the
Gibbs update, one for its local tests and one for the white relay. -/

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

def span (u : ℕ → ℕ) (r : ℝ) (n : ℕ) := ⌊r * u n⌋₊

def siteBox (t : ℝ) (u : ℕ → ℕ) (r : ℝ) (n : ℕ) :=
  localBoxAt (level t u n) (span u r n)

def chamber (t : ℝ) (u : ℕ → ℕ) (w : ℝ) := siteBox t u (3*w/4)
def record (t : ℝ) (u : ℕ → ℕ) (w : ℝ) := siteBox t u (21*w/20)
def relay (u : ℕ → ℕ) (w : ℝ) := span u (6*w/5)

theorem span_limit (h : Realizes ν S p u Q) (hr : 0 < r) :
    Tendsto (span u r) atTop atTop :=
  tendsto_nat_floor_atTop.comp
    ((tendsto_natCast_atTop_atTop.comp h.strict.tendsto_atTop).const_mul_atTop hr)

theorem inside (h : Realizes ν S p u Q) (ht : 0 < t) (hr : 0 < r) (hs : s < r) :
    ∀ᶠ n in atTop, Collar.table h (closedBall (center t) s) n ⊆ (siteBox t u r n : Set Site) := by
  have hh := (tendsto_const_nhds (x := t)).dist (level_limit h ht)
  rw [dist_self] at hh
  filter_upwards [(hh.const_add s).eventually_lt (size_limit h hr.le)
    (by rwa [add_zero] : s+0 < r)] with n hn x hx
  apply (local_iff (Window.mesh h n)).mpr
  rw [Int.cast_natCast]
  exact (dist_triangle _ _ _).trans ((add_le_add (Metric.mem_closedBall.mp hx)
    (center_distance _ _).le).trans hn.le)

theorem outside (h : Realizes ν S p u Q) (ht : 0 < t) (hr : 0 < r) (hs : r < s) :
    ∀ᶠ n in atTop, (siteBox t u r n : Set Site) ⊆ Collar.table h (ball (center t) s) n :=
  box_small h ht (size_limit h hr.le) hs

theorem turned {a r : ℕ} : turn a x ∈ move 0 (box r) ↔ x ∈ localBoxAt a r := by
  rw [localBoxAt,Stiffness.Geometry.mem_move_box,Stiffness.Geometry.mem_move_box]
  simp [Fin.forall_fin_succ,turn_apply,abs_sub_comm]
  tauto

theorem record_relay (hw : 0 < w) (t : ℝ) (u : ℕ → ℕ) (n : ℕ) :
    record t u w n ⊆ siteBox t u (6*w/5) n := by
  have hn : span u (21*w/20) n ≤ span u (6*w/5) n :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith : 21*w/20 ≤ 6*w/5) (Nat.cast_nonneg _))
  exact Finset.map_subset_map.mpr (Critical.Cut.box_subset hn)

theorem covered (h : Realizes ν S p u Q) (t : ℝ) (hw : 0 < w) :
    ∀ᶠ n in atTop, Wall.rim (chamber t u w n) ⊆ record t u w n := by
  have ha := size_limit h (show 0 ≤ 3*w/4 by linarith)
  have hb := size_limit h (show 0 ≤ 21*w/20 by linarith)
  filter_upwards [ha.eventually_lt hb (by linarith : 3*w/4 < 21*w/20)] with n hn
  have hr : span u (3*w/4) n + 1 ≤ span u (21*w/20) n :=
    Nat.cast_lt.mp ((mul_lt_mul_iff_right₀ (Window.mesh h n).property).mp hn)
  exact Finset.sdiff_subset.trans ((XY.Current.Packing.neighborhood_move_subset _ _).trans
    (Finset.map_subset_map.mpr ((Critical.Activation.neighborhood_box _).trans
      (Critical.Cut.box_subset hr))))

end Region

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward
end
