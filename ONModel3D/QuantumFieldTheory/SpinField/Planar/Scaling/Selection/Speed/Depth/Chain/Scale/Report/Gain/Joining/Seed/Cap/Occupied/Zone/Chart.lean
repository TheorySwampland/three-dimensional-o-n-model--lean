module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Zone.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Control the normalized position and its entire reserved radius before selection. A center close to this image pulls back into the original protected ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Zone

open Network Network.Flow Spherical
open Spherical.Mixed (Graph)
open Atlas (chart coord unit unit_pos)
open QFTInfra.Foundation (Point)
open Lens (View Away depth margin)
open Folded (chart_radius chart_size)
open Belt (site reach)
open scoped Classical

local notation "len" => QFTInfra.Foundation.radius

variable {κ : Type} {F : Frame κ} {c : Point 2} {r U R : ℝ} {v : View F c r}
    {M : Spherical.Projection.Registration.Model F} {b : Bool} {g : Graph} {p : Atlas.Space}

theorem controlled (hu : 0 < U) (hg : Away v M U R g) (b : Bool) (j : Fin g.word.1) :
    len (v.moved ((g.place v.axis).2 j).center) ≤ 2 ∧ Belt.reach v U g j ≤ margin F/8 ∧
      site v b g j =
        chart (Lens.pole b) (v.moved (coord v.axis (g.point j))) := by
  have hd := mul_pos (Lens.depth_pos F hu) v.pos
  have hh := chart_radius hg.safe F.ratio_ge v.norm_axis hd hg.remote j
  have hs := chart_size hg.safe F.ratio_ge v.norm_axis hd hg.remote j
  have hp := mul_pos hu F.period_pos
  have ht := v.shrink hu
  have hl := v.scale.property.le
  have hq := mul_pos v.scale.property (show 0 < 4/(depth F U*r) from div_pos (by norm_num) hd)
  refine ⟨?_,?_,?_⟩
  · have he := Mobius.radius_triangle (v.scale.val • ((g.place v.axis).2 j).center) v.shift
    rw [Stress.Geometry.radius_smul hl] at he
    unfold Lens.View.moved
    linarith only [he,v.shift_bound,Lens.margin_pos F,ht,mul_le_mul_of_nonneg_left hh hl,
      mul_pos hp hq]
  · unfold Belt.reach
    linarith only [ht,hq,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hp.le) hl]
  rw [← hg.safe.chart F.ratio_ge v.norm_axis j,Atlas.coord_chart]
  rfl

def back (v : View F c r) (b : Bool) (p : Atlas.Space) : Atlas.Space :=
  chart v.axis (v.scale.val⁻¹ • (coord (Lens.pole b) p - v.shift))

def send (v : View F c r) (b : Bool) (p : Atlas.Space) :=
  chart (Lens.pole b) (v.moved (coord v.axis p))

theorem pull (hu : 0 < U) (hd : 16*(U*F.period) ≤ M.guard)
    (hg : Away v M U R g) (j : Fin g.word.1)
    (hp : ‖p‖ = 1) (h : dist p (site v b g j) ≤ 2*Belt.reach v U g j) :
    send v b (back v b p) = p ∧
      dist (g.point j) (back v b p) ≤ M.guard*g.finalScale F.ratio.val j := by
  let x := ((g.place v.axis).2 j).center
  let t := coord (Lens.pole b) p
  let y := v.scale.val⁻¹ • (t-v.shift)
  have he : v.moved y = t := by
    rw [Lens.View.moved]
    unfold y
    rw [smul_inv_smul₀ v.scale.property.ne',sub_add_cancel]
  obtain ⟨hx,ht,_⟩ := controlled hu hg b j
  have hh : dist p (chart (Lens.pole b) (v.moved x)) ≤ 1/4 := by
    change dist p (site v b g j) ≤ _
    linarith only [ht,h,Lens.margin_le F]
  obtain ⟨ha,h₁⟩ := target (Lens.pole_norm b) hp hx hh
  have hb : v.scale.val * len (x-y) ≤ 8*Belt.reach v U g j := by
    have hc := h₁.trans (mul_le_mul_of_nonneg_left h zero_le_four)
    change len (v.moved x-t) ≤ _ at hc
    rw [← he,Lens.View.moved,Lens.View.moved,add_sub_add_right_eq_sub,
      ← smul_sub,Stress.Geometry.radius_smul v.scale.property.le] at hc
    linarith only [hc]
  have h₂ : chart v.axis x = g.point j := hg.safe.chart F.ratio_ge v.norm_axis j
  refine ⟨?_,?_⟩
  · change send v b (chart v.axis y) = p
    rw [send,Atlas.coord_chart,he]
    exact ha
  have h₃ := mul_le_mul_of_nonneg_right hd (g.final_pos F.ratio_ge j).le
  rw [mul_assoc] at h₃
  refine le_trans ?_ h₃
  rw [← h₂]
  have hv := mul_pos hu F.period_pos
  refine small_pull v.norm_axis (mul_nonneg hv.le (g.final_pos F.ratio_ge j).le) ?_ ?_
  · rw [h₂]
    exact h₃.trans (hg.clear j)
  have h₄ := mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left
    (show v.scale.val * len (x-y) ≤ v.scale.val *
      (8*(U*F.period*((g.place v.axis).2 j).last F.ratio.val)) from
        hb.trans_eq (by unfold Belt.reach;ring)) v.scale.property) (unit_pos x).le
  refine h₄.trans_eq ?_
  rw [← g.place_final F.ratio.val v.axis j]
  unfold x
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Zone
end
