module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Surface.Collar.Area
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Every insertion point can activate at most one untouched letter. The argument uses the reserved physical clearance before the spherical projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Gap.Branch.Collar

open Metric
open QFTInfra.Foundation (Point radius)
open Network Network.Flow
open Letter.Period.Magnetic.Placement (Layout)
open Shield.Frontier.Letter.Activation.Route.Trace.Chart (double_length)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v w : ℝ} {n : ℕ} (L : Layout F u w n)
    {i j : Fin n} (z : Space) {x y : Point 2} {p : Space}

set_option maxHeartbeats 900000

theorem patch_disjoint (hw : w ≤ 1) (hv : u < v)
    (hs : ∀ i j, i ≠ j → (L.scale i).val*v + (L.scale j).val*v ≤
      ‖L.center i-L.center j‖) :
    Pairwise fun i j => Disjoint (patchAt L z v i) (patchAt L z v j) := by
  intro i j hij
  refine Set.disjoint_left.mpr ?_
  rintro p ⟨x,hx,hp⟩ ⟨y,hy,hq⟩
  have hc := (Current.Multiple.norm_le_radius (x-y)).trans
    (double_length z (placed_radius L hw hx) (placed_radius L hw hy))
  have hd := dist_triangle (chart z x) p (chart z y)
  rw [dist_comm (chart z x) p] at hd
  have h₁ := norm_sub_le_norm_sub_add_norm_sub (L.center i) x (L.center j)
  rw [norm_sub_rev (L.center i) x] at h₁
  have h₂ := norm_sub_le_norm_sub_add_norm_sub x y (L.center j)
  linarith only [hx,hy,hp,hq,hc,hd,h₁,h₂,hs i j hij,
    mul_pos (sub_pos.mpr hv) (L.scale i).property,
    mul_pos (sub_pos.mpr hv) (L.scale j).property]

theorem patch_margin (hp : p ∉ patchAt L z v i)
    (hx : ‖x-L.center i‖ ≤ (L.scale i).val*u) :
    (v*(L.scale i).val - ‖x-L.center i‖)/4 ≤ dist p (chart z x) :=
  not_lt.mp fun he => hp ⟨x,hx,he⟩

theorem patch_outside (hp : p ∉ patchAt L z v i)
    (hx : ‖x-L.center i‖ ≤ (L.scale i).val*u) :
    width u v * (L.scale i).val ≤ dist p (chart z x) := by
  unfold width
  linarith only [patch_margin L z hp hx,hx,dist_nonneg (x:=p) (y:=chart z x)]

theorem patch_remote (hu : 0 ≤ u) (hv : u < v) (hv' : v ≤ 1/2)
    (hp : p ∉ patchAt L z v i) (hx : ‖x-L.center i‖ ≤ (L.scale i).val*u) :
    width u v * max (dist p (chart z (L.center i))) ((L.scale i).val/16) ≤
      2 * dist p (chart z x) := by
  have hd := patch_outside L z hp hx
  have h₀ : 0 ≤ width u v := by unfold width; linarith only [hv]
  have h₁ : width u v ≤ 1 := by unfold width; linarith only [hu,hv']
  have hs : 0 < (L.scale i).val := (L.scale i).property
  have h : max (dist p (chart z (L.center i))) ((L.scale i).val/16) ≤
      dist p (chart z x) + (L.scale i).val := by
    refine max_le ((dist_triangle _ (chart z x) _).trans (add_le_add le_rfl ?_)) ?_
    · linarith only [chart_distance z x (L.center i),hx,mul_le_mul_of_nonneg_left hv.le hs.le,
        mul_le_mul_of_nonneg_left hv' hs.le]
    linarith only [hs,dist_nonneg (x:=p) (y:=chart z x)]
  linarith only [mul_le_mul_of_nonneg_left h h₀,
    mul_le_of_le_one_left (dist_nonneg (x:=p) (y:=chart z x)) h₁,hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Gap.Branch.Collar
end
