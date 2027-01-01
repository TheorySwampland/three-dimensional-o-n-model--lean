module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Folded.Protect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Top.Similarity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Footprint.Gap
import Mathlib.Tactic.Positivity

/-! Translate and rescale the selected word in its own hemisphere.
The scalar state changes by the genuine similarity, including all
cut levels. The gap of the image is paid before joining the sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Folded

open Finset Network Network.Flow Network.Flow.Mark Spherical
open Spherical.Mixed (Graph)
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Placement (shift center_shift first_shift last_shift marks_shift)
open Network.Volume (omega_scale omega_translate)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Spherical.Projection.Registration.Model F}
    {z : Atlas.Space} (hz : ‖z‖ = 1) (q : Sphere) (v : Network.Flow.Family)
    {s A : ℝ}


def face : Graph := Graph.single z hz (Letter.Period.Magnetic.Placement.place q.1 q.2 v)

theorem face_center (i : Fin v.1) :
    ((face hz q v).word.2 i).center = q.2.val • (v.2 i).center + q.1 := by
  change (Letter.Period.Magnetic.Placement.shift q.1 ((v.2 i).scale q.2)).center = _
  rw [center_shift,Item.center_scale]

theorem face_count : count (face hz q v).word.2 = count v.2 := by
  refine sum_congr rfl fun i _ => ?_
  change (Letter.Period.Magnetic.Placement.shift q.1 ((v.2 i).scale q.2)).marks = _
  rw [marks_shift,Item.marks_scale]

theorem face_full (ha : 2*M.guard ≤ A)
    (hl : Legal A F.ratio.val v.2) (ht : F.Tuned v)
    {n : ℤ} (hq : q.2.val = F.period^n)
    (hx : ∀ i, QFTInfra.Foundation.radius (q.2.val • (v.2 i).center + q.1) ≤ 2)
    (hs : ∀ i, M.guard*(q.2.val*(v.2 i).last F.ratio.val) ≤ 1) :
    Full M (face hz q v) := by
  refine full_single hz ha (Letter.Period.Magnetic.Placement.legal_place _ _ hl)
    (Letter.Period.Magnetic.Placement.tuned_place _ _ hq ht) ?_ ?_
  · intro i
    change QFTInfra.Foundation.radius ((face hz q v).word.2 i).center ≤ 2
    erw [face_center hz q v i]
    exact hx i
  intro i
  change M.guard*(Letter.Period.Magnetic.Placement.shift q.1 ((v.2 i).scale q.2)).last F.ratio.val ≤ 1
  rw [last_shift,Item.last_scale]
  exact hs i

theorem face_gap (hx : ∀ i, QFTInfra.Foundation.radius (q.2.val • (v.2 i).center + q.1) ≤ 2)
    (hs : 0 ≤ s) (hr : s ≤ 1/8) :
    (face hz q v).gap s ≤ 32^3 * gaps v.2 (32*s/q.2.val) := by
  let p := fun i : Fin v.1 => (v.2 i).center
  let a := fun i : Fin v.1 => (v.2 i).first
  let p' := fun i => q.2.val • p i + q.1
  let a' := fun i => q.2.val*a i
  have hp : (face hz q v).point = Atlas.chart z ∘ p' := by
    funext i
    erw [Graph.point,face_center hz q v i]
    rfl
  have ht : (face hz q v).initialScale = fun i => Atlas.unit (p' i)*a' i := by
    funext i
    erw [Graph.initialScale,face_center hz q v i]
    change Atlas.unit (p' i) * (Letter.Period.Magnetic.Placement.shift q.1 ((v.2 i).scale q.2)).first = _
    rw [first_shift,Item.first_scale]
  have hu (i) : 1/8 ≤ Atlas.unit (p' i) := (by norm_num : (1:ℝ)/8 ≤ 1/2).trans (hemisphere (hx i))
  have hv := Projection.Footprint.gap hz hu
    (a := a') (fun i => mul_pos q.2.property (v.2 i).first_pos) hs hr
  unfold p' a' at hv
  rw [omega_translate] at hv
  rw [Graph.gap,hp,ht]
  unfold p' a'
  have hh := omega_scale p a q.2.property (div_nonneg
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 32) hs) q.2.property.le)
  rw [mul_div_cancel₀ _ q.2.property.ne'] at hh
  exact hv.trans_eq (congrArg (fun r => 32^3*r) hh)

variable [Fintype κ] {o : F.Tables} {t : Grade.Gain F o} {b : Book κ} {η : Wide} {C Δ : ℝ}

theorem face_state (p : Grade.Sample t b η C A Δ) (hf : Fit F)
    (hl : Legal F.protect F.ratio.val v.2) :
    (face hz q v).state z b p.L p.D F = affine ℝ q (b.state p.L p.D F v) := by
  rw [face,Graph.ordinary _ z b p.L p.D F (fun _ => rfl),Graph.single_place]
  exact Projection.MarkStep.Top.transformed p hf q hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Folded
end
