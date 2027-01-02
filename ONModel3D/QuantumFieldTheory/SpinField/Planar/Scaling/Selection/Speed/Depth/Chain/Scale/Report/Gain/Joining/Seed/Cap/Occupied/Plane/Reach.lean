module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Omit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Horizon
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Anchor every initial root, including the cells without deleted stations, in a single fixed multiple of the inversion radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane

open Network Network.Flow Spherical Finset
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Occupied.Mirror (district distant)
open Kelvin (anchor)
open Recovery.Layer.Match
open scoped Classical

variable {κ : Type} {F : Frame κ} {U : ℝ} {K m R N n β : ℕ} {i z : Site}
    {V X : Finset Site} {v : Lens.View F (anchor z N) (Kelvin.size m R N).val}

local notation "ρ₀" => Subtype.val (Kelvin.size m R N)
local notation "μ₀" => Recovery.Letter.Bump.mesh
local notation "δ₀" => 2*(Lens.depth F U+1)

def scope (F : Frame κ) (U : ℝ) (β K m : ℕ) :=
  max (Lens.depth F U+24*(β:ℝ)^3) (1+6*(β:ℝ)^3+7/4*(((K:ℝ)+1)*width m))

theorem scope_lower (F : Frame κ) (U : ℝ) (β K m : ℕ) : 1 ≤ scope F U β K m :=
  le_trans (by
    have h₀ : 0 ≤ 6*(β:ℝ)^3 := by positivity
    have h₁ : 0 ≤ (7:ℝ)/4*(((K:ℝ)+1)*width m) := by positivity
    exact (le_add_of_nonneg_right h₀).trans (le_add_of_nonneg_right h₁))
    (le_max_right ..)

theorem chart_upper (x y : Point 2) :
    dist (Atlas.chart Atlas.north x) (Atlas.chart Atlas.north y) ≤ 7/4*‖x-y‖ := by
  rw [Atlas.chart_dist]
  have hu : Real.sqrt (Atlas.unit x*Atlas.unit y) ≤ 1 := Real.sqrt_le_one.mpr
    ((mul_le_of_le_one_left (Atlas.unit_pos _).le (Atlas.unit_le _)).trans (Atlas.unit_le _))
  exact (mul_le_of_le_one_left (Mobius.radius_nonneg _) hu).trans (sharp _)

theorem reaches (hn : 0 < n) (ht : 60*(1/(n:ℝ)) < (β:ℝ)^3*(μ₀ N).val)
    (v : Lens.View F (anchor z N) ρ₀) (U : ℝ)
    (j : Atlas.Cell n) (hj : j ∈ marked hn N (deleted V z K m R) v U) :
    dist j.center (-v.axis) ≤ scope F U β K m * ρ₀ := by
  have hp : 0 < ρ₀ := (Kelvin.size m R N).property
  have hh := lattice_radius ht m R
  rcases mem_union.mp hj with hj|hj
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left ..) hp.le)
    rw [add_mul,mul_assoc]
    exact (mem_filter.mp hj).2.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hh (by norm_num)))
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  let x := Atlas.chart Atlas.north (Stair.point N i)
  let y := Atlas.chart Atlas.north (anchor z N)
  let j := color hn N (deleted V z K m R) i
  have h₁ : dist j.center x ≤ 6*(1/(n:ℝ)) := (dist_comm ..).trans_le (distance_color hn _ _ _)
  have h₂ := (chart_upper (Stair.point N i) (anchor z N)).trans
    (mul_le_mul_of_nonneg_left (deleted_distance N hi) (by norm_num))
  have h₃ : dist y (-v.axis) ≤ ρ₀ := (dist_comm ..).trans_le v.near
  refine (dist_triangle j.center x _).trans ((add_le_add h₁
    ((dist_triangle x y _).trans (add_le_add h₂ h₃))).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) hp.le)
  linarith only [hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane
end
