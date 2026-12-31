module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Lune.Annulus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cell.Face
import Mathlib.Tactic.Linarith

/-! Both placed long arcs strictly cover their old closures
as the angular radius increases. The same holds for their overlap. -/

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

open UniqueCFT.Geometry (angleWidth)
open UniqueCFT.Entropy.Sweep (magnify)
open UniqueCFT.Entropy.Sweep

def strand (z : ℝ × ℝ) (u v : ℝ) :=
  magnify (orbit z) (Physical.arc u v (Loop.Ratio.radius z))

theorem east_eq (z : ℝ × ℝ) :
    east z = strand z (8*angleWidth - (-(π/4))) (20*angleWidth - (-(π/4))) :=
  congrArg (magnify (orbit z)) (Refined.Cell.preimage_arc (-(π/4)) (8*angleWidth) (20*angleWidth) (Loop.Ratio.radius z))

theorem west_eq (z : ℝ × ℝ) :
    west z = strand z (0 - (-(π/4))) (12*angleWidth - (-(π/4))) :=
  congrArg (magnify (orbit z)) (Refined.Cell.preimage_arc (-(π/4)) 0 (12*angleWidth) (Loop.Ratio.radius z))

theorem strand_eq (hz : z ∈ patch) (u v : ℝ) :
    strand z u v = ArcLoop.region (orbit z) (length z) u v := by
  rw [strand,Physical.arc,Physical.arc_scale (orbit_pos hz),mul_one,length]

theorem orbit_gap (u d e : ℝ) :
    dist (ArcLoop.orbit d u) (ArcLoop.orbit e u) = |d-e| := by
  rw [dist_eq_norm,ArcLoop.orbit,ArcLoop.orbit,← sub_mul,norm_mul,
    Circle.norm_coe,mul_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]

theorem strand_grows (ht : θ ∈ belt) (hr : r ∈ widths) (hs : s ∈ widths) (hl : r < s)
    (u v : ℝ) : closure (strand (θ,r) u v) ⊆ strand (θ,s) u v := by
  rw [strand_eq (z := (θ,r)) ⟨ht,hr⟩,strand_eq (z := (θ,s)) ⟨ht,hs⟩]
  intro x hx
  have he := expands ht hr hs hl
  obtain ⟨y,hy,hd⟩ := Metric.mem_closure_iff.mp hx _ (sub_pos.mpr he)
  obtain ⟨a,ha,hu⟩ := ArcLoop.mem.mp hy
  refine ArcLoop.mem.mpr ⟨a,ha,?_⟩
  have h₁ := dist_triangle x y (ArcLoop.orbit (orbit (θ,r)) a)
  have h₂ := dist_triangle x (ArcLoop.orbit (orbit (θ,r)) a)
    (ArcLoop.orbit (orbit (θ,s)) a)
  rw [orbit_gap] at h₂
  linarith only [hd,hu,h₁,h₂]

theorem overlap_grows (ht : θ ∈ belt) (hr : r ∈ widths) (hs : s ∈ widths) (hl : r < s) :
    closure (overlap (θ,r)) ⊆ overlap (θ,s) := by
  simp only [overlap,east_eq,west_eq]
  exact fun _ hx => ⟨strand_grows ht hr hs hl _ _ (closure_mono inter_subset_left hx),
    strand_grows ht hr hs hl _ _ (closure_mono inter_subset_right hx)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Lune
end
