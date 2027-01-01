module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Folded.Face
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Top.Local

/-! Read a pair of selected ordinary words against a single table
on the new sphere. The same bilinear continuation works for every
legal pair that avoids the chosen common pole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Folded

open Finset Network Network.Flow Network.Flow.Mark Spherical
open Spherical.Mixed (Graph)
open Spherical.Mixed.Terminal (Same)
open Spherical.Projection.Registration.Patch.Cut (OpenAt)
open Spherical.Projection.Registration
open scoped Classical

variable {κ : Type} [Fintype κ] {F : Frame κ} {M : Spherical.Projection.Registration.Model F}
    {o : F.Tables} {t : Grade.Gain F o} {b : Book κ} {η : Wide} {C A Δ : ℝ}
    (p : Grade.Sample t b η C A Δ) {z v w : Atlas.Space}
    (hz : ‖z‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (q r : Sphere) {x y : Network.Flow.Family}

local notation "σ" => b.state p.L p.D F

structure Visible (M : Spherical.Projection.Registration.Model F)
    {z : Atlas.Space} (hz : ‖z‖ = 1) (w : Atlas.Space) (q : Sphere)
    (x : Network.Flow.Family) : Prop where
  legal : Legal F.protect F.ratio.val x.2
  full : Full M (face hz q x)
  clear : OpenAt M w (face hz q x)

include hw in
theorem visible (hf : Fit F) (hx : Visible M hz w q x) :
    affine ℝ q ((σ) x) ∈ Mixed.Magnetic.allowed ℝ z w := by
  have ho : OpenAt M z (face hz q x) := Projection.MarkStep.Top.own
    hx.full.internal (fun _ => rfl)
  have hc := Graph.carries_state b p.D hf hx.full.safety M.spacing hx.full.internal
    hz ho hw hx.clear (Mixed.Magnetic.agree p.data.conformal hz hw)
  rw [← face_state hz q x p hf hx.legal]
  exact hc.1

include hw in
set_option maxHeartbeats 1000000 in
theorem joint_table (hf : Fit F) :
    ∃ O : Space ℝ →ₗ[ℝ] Space ℝ →ₗ[ℝ] ℝ,
      (∀ x y, Same p.L x y → ∀ a, O x a = O y a) ∧
      (∀ x y, Same p.L x y → ∀ a, O a x = O a y) ∧
      (∀ x y, affine ℝ q x ∈ Mixed.Magnetic.allowed ℝ z w →
        affine ℝ r y ∈ Mixed.Magnetic.allowed ℝ v w →
        O x y = Mixed.Magnetic.joint p z v w (affine ℝ q x) (affine ℝ r y)) ∧
      ∀ x y, Visible M hz w q x → Visible M hv w r y →
        Patch.Separated M (face hz q x) (face hv r y) →
        O ((σ) x) ((σ) y) =
          Mixed.Magnetic.globalAt p M (Patch.union (face hz q x) (face hv r y)) := by
  obtain ⟨O,h₁,h₂,he⟩ := Mixed.Magnetic.exterior p q r hz hv hw
  refine ⟨O,h₁,h₂,he,fun x y hx hy hs => ?_⟩
  rw [he _ _ (visible p hz hw q hf hx) (visible p hv hw r hf hy),
    ← face_state hz q x p hf hx.legal,← face_state hv r y p hf hy.legal]
  exact Mixed.Magnetic.joint_read p hf hx.full.toPacked hy.full.toPacked hs hz hv hw
    (Projection.MarkStep.Top.own hx.full.internal (fun _ => rfl))
    (Projection.MarkStep.Top.own hy.full.internal (fun _ => rfl)) hx.clear hy.clear

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Folded
end
