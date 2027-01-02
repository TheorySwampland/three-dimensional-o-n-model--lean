module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket.Registered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Cap
import Mathlib.Tactic.Linarith

/-! Choose a safe chart for the entire observation. Every local subgraph
can use the original centre and fits inside either chart with a uniform bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Polar

open Spherical
open Spherical.Atlas (Space)
open Spherical.Mixed (Graph)
open Spherical.Mixed.Graph
open MeasureTheory Finset
open scoped Classical

variable {D B R : ℝ} {z : Space} {g u : Graph}
    {i j : Fin g.word.1}


open Network Network.Flow
open Projection.Registration (Model)
open Atlas (Cell)
open QFTInfra.Foundation (radius)
variable {κ I : Type} {F : Frame κ} {M : Model F} {p : I → Space} {S : Finset I}
    {C s : ℝ} {n : ℕ}

theorem registered (hg : M.Valid p s S g) (hD : 2 ≤ M.guard)
    (hs : 0 ≤ s) (hm : M.radius*s ≤ 1) (z : Space) :
    g.Clearance (M.guard/2) F.ratio.val (axis M.guard F.ratio.val z g) ∧
      dist (axis M.guard F.ratio.val z g) z ≤ 3/2*(M.radius*s) :=
  ⟨axis_clear hD F.ratio_ge hg.2.1 (fun i => (Mixed.Pocket.radius_bound hg i).trans hm),
    axis_near hD F.ratio_ge (mul_nonneg M.radius_pos.le hs) hm
      (Mixed.Pocket.radius_bound hg)⟩

theorem close_cap (hu : M.Valid p s S u) (hs : 0 ≤ s) (hC : 1 ≤ C)
    (hl : ∀ i, dist (u.point i) z ≤ C*(M.radius*s)) :
    u.Cap F.ratio.val (C*(M.radius*s)) z := by
  intro i
  exact ⟨hl i,(le_mul_of_one_le_left (final_pos F.ratio_ge i).le M.guard_pos).trans
    ((Mixed.Pocket.radius_bound hu i).trans
      (le_mul_of_one_le_left (mul_nonneg M.radius_pos.le hs) hC))⟩

theorem direct (hu : M.Valid p s S u) (hs : 0 ≤ s) (hC : 1 ≤ C)
    (hc : C*(M.radius*s) ≤ 1) (hz : ‖z‖ = 1)
    (hl : ∀ i, dist (u.point i) z ≤ C*(M.radius*s)) :
    u.Clearance (M.guard/2) F.ratio.val z ∧ axis M.guard F.ratio.val z u = z := by
  have hb := close_cap hu hs hC hl
  have h : u.Clearance (M.guard/2) F.ratio.val z := by
    intro i
    have ha := Mixed.Pocket.radius_bound hu i
    have hd := le_mul_of_one_le_left (mul_nonneg M.radius_pos.le hs) hC
    linarith only [ha,hb.away hz hc i,hd,hc]
  exact ⟨h,axis_of_clear h⟩

theorem recenter {y : Space} (hu : u.Cap B (C*R) z) (hy : dist y z ≤ 3/2*R) (hr : 0 ≤ R) :
    u.Cap B ((C+3/2)*R) y := by
  intro i
  rw [add_mul]
  exact ⟨(dist_triangle_right (u.point i) y z).trans (add_le_add (hu i).1 hy),
    (hu i).2.trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) hr))⟩

theorem in_both {T : Finset I} (hg : M.Valid p s S g) (hu : M.Valid p s T u)
    (hD : 2 ≤ M.guard) (hs : 0 ≤ s) (hC : 1 ≤ C) (hm : M.radius*s ≤ 1)
    (hl : ∀ i, dist (u.point i) z ≤ C*(M.radius*s)) :
    u.Cap F.ratio.val (C*(M.radius*s)) z ∧
      u.Cap F.ratio.val ((C+3/2)*(M.radius*s)) (axis M.guard F.ratio.val z g) := by
  have hc := close_cap hu hs hC hl
  exact ⟨hc,recenter hc (registered hg hD hs hm z).2 (mul_nonneg M.radius_pos.le hs)⟩

theorem both_radii {T : Finset I} (hg : M.Valid p s S g) (hu : M.Valid p s T u)
    (hD : 2 ≤ M.guard) (hs : 0 ≤ s) (hC : 1 ≤ C) (hc : (C+3/2)*(M.radius*s) ≤ 1)
    (hz : ‖z‖ = 1) (hl : ∀ i, dist (u.point i) z ≤ C*(M.radius*s)) (i : Fin u.word.1) :
    QFTInfra.Foundation.radius ((u.place z).2 i).center ≤ 2*(C*(M.radius*s)) ∧
      QFTInfra.Foundation.radius ((u.place (axis M.guard F.ratio.val z g)).2 i).center ≤
        2*((C+3/2)*(M.radius*s)) := by
  have hr := mul_nonneg M.radius_pos.le hs
  have hq : C*(M.radius*s) ≤ 1 := (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (show (0:ℝ) ≤ 3/2 by norm_num)) hr).trans hc
  have hm := (le_mul_of_one_le_left hr hC).trans hq
  obtain ⟨h₁,h₂⟩ := in_both hg hu hD hs hC hm hl
  have h₀ := zero_le_one.trans hC
  exact ⟨h₁.radius_le hz hq F.ratio_ge (mul_nonneg h₀ hr) i,
    h₂.radius_le (axis_norm _ _ hz _) hc F.ratio_ge
      (mul_nonneg (add_nonneg h₀ (by norm_num)) hr) i⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Polar
end
