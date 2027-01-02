module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Belt.Equatorial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.Select
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Use each original last scale when testing separation from the middle graph. Every selected item lies in the corresponding reserved ball, so selection preserves this separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Belt

open Network Network.Flow Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration
open QFTInfra.Foundation (Point)
open Lens (View pole wider)
open Folded (Selected)
open Letter.Period.Magnetic.Placement (last_shift)
open scoped Classical

variable {κ : Type} {F : Frame κ} {c : Point 2} {r U K : ℝ}
    {g J : Graph} {x : Network.Flow.Family} {v : View F c r}
    {m : Spherical.Projection.Registration.Model F} {b : Bool}

def site (v : View F c r) (b : Bool) (g : Graph) (j : Fin g.word.1) :=
  Atlas.chart (pole b) (v.moved ((g.place v.axis).2 j).center)

def reach (v : View F c r) (U : ℝ) (g : Graph) (j : Fin g.word.1) :=
  v.scale.val * (U*F.period*((g.place v.axis).2 j).last F.ratio.val)

def Loose (v : View F c r) (D U : ℝ) (b : Bool) (J g : Graph) :=
  ∀ i j, D*J.finalScale F.ratio.val i + reach v U g j <
    dist (J.point i) (site v b g j)

theorem contained (h : Selected (wider F U) g v.axis K x) (hu : m.guard ≤ U)
    (b : Bool) (i : Fin x.1) :
    ∃ j, dist ((v.placed b x).point i) (site v b g j) +
      m.guard*(v.placed b x).finalScale F.ratio.val i ≤ reach v U g j := by
  obtain ⟨j,hj⟩ := h.held i
  refine ⟨j,?_⟩
  have hd : dist ((v.placed b x).point i) (site v b g j) ≤
      v.scale.val * QFTInfra.Foundation.radius
        ((x.2 i).center-((g.place v.axis).2 j).center) := by
    erw [v.point b x i]
    change dist (Atlas.chart (pole b) (v.moved (x.2 i).center))
      (Atlas.chart (pole b) (v.moved ((g.place v.axis).2 j).center)) ≤ _
    refine (Atlas.chart_short ..).trans_eq ?_
    rw [Lens.View.moved,Lens.View.moved,add_sub_add_right_eq_sub,← smul_sub,
      Stress.Geometry.radius_smul v.scale.property.le]
  let a := Letter.Period.Magnetic.Placement.shift v.shift ((x.2 i).scale v.scale)
  have hf : m.guard*(v.placed b x).finalScale F.ratio.val i ≤
      v.scale.val*(U*(x.2 i).last F.ratio.val) := by
    refine (Folded.last_le (zero_le_one.trans m.guard_pos) F.ratio_ge a).trans ?_
    rw [show a.last F.ratio.val = v.scale.val*(x.2 i).last F.ratio.val by
      unfold a; rw [last_shift,Item.last_scale],mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu
      ((x.2 i).last_pos F.ratio_ge).le) v.scale.property.le
  refine (add_le_add hd hf).trans ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left hj v.scale.property.le

theorem Loose.separated (hd : Loose v m.guard U b J g)
    (hx : Selected (wider F U) g v.axis K x) (hu : m.guard ≤ U) :
    Patch.Separated m J (v.placed b x) := by
  intro i l
  obtain ⟨j,hj⟩ := contained hx hu b l
  exact lt_of_not_ge fun hk => by
    linarith only [hk,hj,hd i j,
      dist_triangle (J.point i) ((v.placed b x).point l) (site v b g j)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Belt
end
