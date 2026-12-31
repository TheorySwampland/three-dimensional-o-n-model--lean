module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Lune.Size
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Table.Pole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Latitude
import Mathlib.Tactic.Linarith

/-! In the strip around the imaginary axis the overlap
coincides with the whole annulus. Each of the two differences
lies on a prescribed side of this strip. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Lune

open Set Real Metric
open Loop (patch)
open Refined.Latitude (belt widths)
open Refined.Table (annulus innerRadius outerRadius)
open Corner.Shape (radius radius_pos radius_strict)
open Physical (thickness)
open scoped Pointwise

variable {θ r s t e b w h l a : ℝ} {z : ℝ × ℝ} {x y : ℂ}

open UniqueCFT.Entropy.Sweep (magnify)

def east (z : ℝ × ℝ) := magnify (orbit z) (Physical.outer (Loop.Ratio.radius z))
def west (z : ℝ × ℝ) := magnify (orbit z) (Physical.inner (Loop.Ratio.radius z))
def overlap (z : ℝ × ℝ) := east z ∩ west z

theorem crossed (hz : z ∈ patch) : Crossed (east z) (west z) :=
  Read.scale_crossed (Refined.Table.pole_crossed (ratio_mem hz)) (orbit_pos hz)

theorem total (hz : z ∈ patch) : east z ∪ west z = annulus z := by
  rw [← Refined.Table.placed_annulus hz,← Refined.Table.ring_union (ratio_mem hz)]
  exact (smul_set_union (a := orbit z) (t₁ := Physical.outer (Loop.Ratio.radius z))
    (t₂ := Physical.inner (Loop.Ratio.radius z))).symm

theorem inside (hz : z ∈ patch) : overlap z ⊆ annulus z := by
  rw [← total hz]
  exact inter_subset_left.trans subset_union_left

theorem annulus_mem : x ∈ annulus z ↔ innerRadius z < ‖x‖ ∧ ‖x‖ < outerRadius z := by
  rw [Refined.Table.annulus,Set.mem_sdiff,mem_ball_zero_iff,mem_closedBall_zero_iff,not_le,and_comm]

theorem cover (hz : z ∈ patch) (ht : x ∈ annulus z) : ‖x‖ ≤ 48 :=
  (annulus_mem.mp ht).2.le.trans ((upper_bound hz).trans (by norm_num))

theorem spacing (hz : z ∈ patch) : 2*thickness (Loop.Ratio.radius z) ≤ 1 := by
  have ht : thickness (Loop.Ratio.radius z) ≤ 1/2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith only [(ratio_mem hz).1])
  linarith only [ht]

theorem right (hz : z ∈ patch) (hx : x ∈ east z \ west z) : 1/60 ≤ x.re := by
  let k := Loop.Ratio.radius z
  have hg := Physical.gap_one (ratio_mem hz)
  have hm := orbit_pos hz
  change x ∈ orbit z • Physical.outer k \ orbit z • Physical.inner k at hx
  rw [← smul_set_sdiff₀ hm.ne'] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  have hp := Price.Pole.right (z := y) hg.pos (spacing hz) hy
  have hl := length_ge hz
  rw [length] at hl
  rw [Complex.smul_re,smul_eq_mul]
  linarith only [hl,mul_le_mul_of_nonneg_left hp hm.le]

theorem left (hz : z ∈ patch) (hx : x ∈ west z \ east z) : x.re ≤ -(1/60) := by
  let k := Loop.Ratio.radius z
  have hg := Physical.gap_one (ratio_mem hz)
  have hm := orbit_pos hz
  change x ∈ orbit z • Physical.inner k \ orbit z • Physical.outer k at hx
  rw [← smul_set_sdiff₀ hm.ne'] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  have hp := Price.Pole.left (z := y) hg.pos (spacing hz) hy
  have hl := length_ge hz
  rw [length] at hl
  rw [Complex.smul_re,smul_eq_mul]
  linarith only [hl,mul_le_mul_of_nonneg_left hp hm.le]

theorem far (hz : z ∈ patch) (hx : x ∈ annulus z \ overlap z) : 1/60 ≤ |x.re| := by
  obtain ⟨ht,hu⟩ := hx
  rw [← total hz] at ht
  rcases ht with he|hw
  · exact (right hz ⟨he,fun h => hu ⟨he,h⟩⟩).trans (le_abs_self _)
  linarith only [left hz ⟨hw,fun h => hu ⟨h,hw⟩⟩,neg_le_abs x.re]

theorem near (hz : z ∈ patch) (ht : x ∈ annulus z) (hx : |x.re| < 1/60) :
    x ∈ overlap z :=
  by_contra fun hi => hx.not_ge (far hz ⟨ht,hi⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Lune
end
