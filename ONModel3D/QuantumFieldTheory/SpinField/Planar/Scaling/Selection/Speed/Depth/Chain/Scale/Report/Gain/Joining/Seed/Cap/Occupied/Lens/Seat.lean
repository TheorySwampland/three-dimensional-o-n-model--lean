module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Folded.Read
import Mathlib.Tactic.Linarith

/-! The selected families can be registered on the two hemispheres
and read at the same equatorial pole. All selected sites have the
same native period and the required separation across the equator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.View

open Network Network.Flow Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration
open QFTInfra.Foundation (Point)
open Folded (Selected Visible face)
open Letter.Period.Magnetic.Placement (last_shift)
open Acceleration.Start

variable {κ : Type} {F : Frame κ} {c : Point 2} {r A K : ℝ}
    {g h : Graph} {x y : Network.Flow.Family} (v : View F c r)
    {M : Spherical.Projection.Registration.Model F}

local notation "length₀" => QFTInfra.Foundation.radius

def placed (b : Bool) (x : Network.Flow.Family) := face (pole_norm b) v.pose x

theorem point (b : Bool) (x : Network.Flow.Family) (i : Fin x.1) :
    (v.placed b x).point i = Atlas.chart (Lens.pole b) (v.moved (x.2 i).center) := by
  exact congrArg (Atlas.chart (Lens.pole b)) (Folded.face_center (pole_norm b) v.pose x i)

theorem allowance (ha : 2*M.guard ≤ A) (hs : g.Safe F.ratio.val v.axis)
    (hd : v.remote A g) (hy : Selected {F with protect := A} g v.axis K x)
    (i : Fin x.1) : M.guard * (v.scale.val*(x.2 i).last F.ratio.val) ≤ margin F/8 := by
  have hp := (zero_lt_one.trans_le M.guard_pos)
  have hu := v.contained (by linarith only [hp,ha]) hs hd hy i
  have hl := mul_le_mul_of_nonneg_right (by linarith only [hp,ha] : M.guard ≤ A)
    ((x.2 i).last_pos F.ratio_ge).le
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (hl.trans
    (le_add_of_nonneg_left (Mobius.radius_nonneg _))) v.scale.property.le).trans hu

theorem last (ha : 2*M.guard ≤ A) (hs : g.Safe F.ratio.val v.axis)
    (hd : v.remote A g) (hy : Selected {F with protect := A} g v.axis K x)
    (b : Bool) (i : Fin x.1) :
    M.guard * (v.placed b x).finalScale F.ratio.val i ≤ margin F/8 := by
  let a := Letter.Period.Magnetic.Placement.shift v.shift ((x.2 i).scale v.scale)
  refine (Folded.last_le (zero_le_one.trans M.guard_pos) F.ratio_ge a).trans ?_
  rw [show a.last F.ratio.val = v.scale.val*(x.2 i).last F.ratio.val by
    unfold a; rw [last_shift,Item.last_scale]]
  exact v.allowance ha hs hd hy i

theorem visible (hf : Fit F) (ha : 2*M.guard ≤ A) (hs : g.Safe F.ratio.val v.axis)
    (hd : v.remote A g) (hy : Selected {F with protect := A} g v.axis K x)
    (b : Bool) : Visible M (pole_norm b) equator v.pose x := by
  have hh := (Mixed.Graph.span hf M.spacing).1
  have h₀ : F.protect ≤ A := by linarith only [ha,hh,hf.one]
  have hu := hf.pos.trans_le h₀
  obtain ⟨n,hn⟩ := v.quantized
  refine ⟨Stitch.relax hf.one h₀ F.ratio_ge hy.legal,?_,?_⟩
  · refine Folded.face_full (pole_norm b) v.pose x ha hy.legal hy.tuned hn ?_ ?_
    · intro i
      change length₀ (v.moved (x.2 i).center) ≤ 2
      linarith only [v.position hu hs hd hy i,margin_pos F]
    intro i
    exact (v.allowance ha hs hd hy i).trans (by linarith only [margin_le F])
  intro i
  change M.guard / 2 * (v.placed b x).finalScale F.ratio.val i ≤
    dist ((v.placed b x).point i) (-equator)
  erw [v.point b x i]
  refine le_trans ?_ (Lens.gap b (margin_pos F) (v.position hu hs hd hy i))
  linarith only [v.last ha hs hd hy b i,margin_pos F]

theorem separated (ha : 2*M.guard ≤ A) (hs : g.Safe F.ratio.val v.axis)
    (ht : h.Safe F.ratio.val v.axis) (hd : v.remote A g) (he : v.remote A h)
    (hx : Selected {F with protect := A} g v.axis K x)
    (hy : Selected {F with protect := A} h v.axis K y) :
    Patch.Separated M (v.placed true x) (v.placed false y) := by
  intro i j
  have hu : 0 < A := by linarith only [ha,M.guard_pos]
  erw [v.point true x i,v.point false y j]
  refine lt_of_lt_of_le ?_ (across (margin_pos F)
    (v.position hu hs hd hx i) (v.position hu ht he hy j))
  linarith only [v.last ha hs hd hx true i,v.last ha ht he hy false j,margin_pos F]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.View
end
