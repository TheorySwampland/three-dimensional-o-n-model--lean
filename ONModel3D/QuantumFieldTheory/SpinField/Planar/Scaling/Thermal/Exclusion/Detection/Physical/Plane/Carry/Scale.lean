module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Clear.Layer

/-! The exact integer box around the turned plane lies in any
fixed larger physical ball for sufficiently fine meshes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn

open Filter MeasureTheory
open Wall (Pair vacuum)
open Wall.Separation Wall.Separation.Patch
open StatisticalMechanics PhaseDiagram
open Detection.Positive Detection.Positive.Cross
open Positive.Cross.Signed (Sector Label)
open Selection.Threshold (Fiber)
open Critical Uniqueness
open QFTInfra.Foundation
open Recovery (location)
open Wall.Separation (Window)
open Collar (table)
open Metric (ball)
open scoped Classical Topology

variable {ν : ProbabilityMeasure Patch.Spin} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {t w s r δ : ℝ}

theorem distance_scaled (a : Spacing) (x y : Site) :
    dist (location a x) (location a y) = a.val * dist x y := by
  have h (i) : dist (location a x i) (location a y i) = a.val * dist (x i) (y i) := by
    rw [Real.dist_eq,Int.dist_eq,location,location,← mul_sub,abs_mul,
      abs_of_pos a.property]
  apply le_antisymm
  · refine (dist_pi_le_iff (mul_nonneg a.property.le dist_nonneg)).mpr fun i => ?_
    rw [h]
    exact mul_le_mul_of_nonneg_left (dist_le_pi_dist _ _ _) a.property.le
  rw [← le_div_iff₀' a.property]
  refine (dist_pi_le_iff (div_nonneg dist_nonneg a.property.le)).mpr fun i => ?_
  rw [le_div_iff₀' a.property,← h]
  exact dist_le_pi_dist _ _ _

theorem location_center (a : Spacing) (c : ℤ) :
    location a (Pi.single 2 c) = center (a.val * c) := by
  funext i
  by_cases hi : i = 2
  · subst i
    simp [location,center]
  simp [location,center,hi]

theorem center_distance (t s : ℝ) : dist (center t) (center s) = dist t s := by
  have he : center t - center s = center (t-s) := by
    funext i
    by_cases h : i = 2
    · subst i
      simp [center]
    simp [center,h]
  rw [dist_eq_norm,he,center,Pi.norm_single,dist_eq_norm]

theorem local_iff (a : Spacing) {x : Site} {c : ℤ} {r : ℕ} :
    x ∈ localBoxAt c r ↔ dist (location a x) (center (a.val * c)) ≤ a.val * r := by
  rw [← location_center,distance_scaled,mul_le_mul_iff_right₀ a.property,
    Stiffness.Geometry.dist_le_iff,localBoxAt,Stiffness.Geometry.mem_move_box]

theorem size_limit (h : Realizes ν S p u Q) (hr : 0 ≤ r) :
    Tendsto (fun n => (Wall.Separation.Window.mesh h n).val * (⌊r * u n⌋₊ : ℝ)) atTop (𝓝 r) := by
  refine ((tendsto_nat_floor_mul_div_atTop hr).comp
    (tendsto_natCast_atTop_atTop.comp h.strict.tendsto_atTop)).congr fun n => ?_
  change (⌊r * (u n:ℝ)⌋₊:ℝ) / u n = (u n:ℝ)⁻¹ * _
  rw [div_eq_inv_mul]

theorem box_small (h : Realizes ν S p u Q) (ht : 0 < t) {b : ℕ → ℕ}
    (hb : Tendsto (fun n => (Wall.Separation.Window.mesh h n).val * (b n:ℝ)) atTop (𝓝 s))
    (hs : s < r) :
    ∀ᶠ n in atTop, (localBoxAt (level t u n) (b n) : Set Site) ⊆
      table h (ball (center t) r) n := by
  have hh := (level_limit h ht).dist (tendsto_const_nhds (x := t))
  rw [dist_self] at hh
  filter_upwards [(hb.add hh).eventually_lt_const (by rwa [add_zero] : s+0 < r)] with n hn x hx
  have he := (local_iff (Wall.Separation.Window.mesh h n)).mp hx
  rw [Int.cast_natCast] at he
  exact Metric.mem_ball.mpr ((dist_triangle _ _ _).trans_lt
    ((add_le_add he (center_distance _ t).le).trans_lt hn))

theorem TwoSites.localize {c : ℤ} {n r : ℕ} {p : Pair} (hp : TwoSites p c n r) :
    DependsOn p.source (localBoxAt c (2*n) : Set Site) := by
  have he {x : Site} {b : ℤ} (hb : |b-c| ≤ (n:ℤ)) (hx : x ∈ localBoxAt b r) :
      x ∈ localBoxAt c (2*n) := by
    refine Stiffness.Geometry.mem_move_box.mpr fun i => ?_
    have h₀ := hp.gap
    have h₁ := abs_le.mp hb
    have h₂ := abs_le.mp (Stiffness.Geometry.mem_move_box.mp hx i)
    simp only [Pi.single_apply,abs_le] at h₂ ⊢
    split_ifs at h₂ ⊢ <;> omega
  exact fun _ _ h => congrArg₂ (· * ·) (hp.top fun _ hx => h _ (he (b := c+n) (by rw [abs_le]; omega) hx))
    (hp.bottom fun _ hx => h _ (he (b := c-n) (by rw [abs_le]; omega) hx))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn
end
