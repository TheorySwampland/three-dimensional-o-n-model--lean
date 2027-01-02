module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Folded.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Raw.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Raw.Similarity

/-! Use the printed raw scalar for the selected pair. The same table applies before any construction of a positive field law. -/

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
    (p : Grade.Raw t b η C A Δ) {z v w : Atlas.Space}
    (hz : ‖z‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (q r : Sphere) {x y : Network.Flow.Family}

local notation "σ" => b.state p.L p.D F


theorem face_state_raw (hz : ‖z‖ = 1) (q : Sphere) (x : Network.Flow.Family)
    (p : Grade.Raw t b η C A Δ) (hf : Fit F) (hl : Legal F.protect F.ratio.val x.2) :
    (face hz q x).state z b p.L p.D F = affine ℝ q (b.state p.L p.D F x) := by
  rw [face,Graph.ordinary _ z b p.L p.D F (fun _ => rfl),Graph.single_place]
  exact Projection.MarkStep.Top.Raw.transformed p hf q hl

include hw in
theorem visible_raw (hf : Fit F) (hx : Visible M hz w q x) :
    affine ℝ q ((σ) x) ∈ Mixed.Magnetic.allowed ℝ z w := by
  have ho : OpenAt M z (face hz q x) := Projection.MarkStep.Top.own
    hx.full.internal (fun _ => rfl)
  have hc := Graph.carries_state b p.D hf hx.full.safety M.spacing hx.full.internal
    hz ho hw hx.clear (Mixed.Magnetic.Raw.agree p.exchangeable p.continuous p.conformal hz hw)
  rw [← face_state_raw hz q x p hf hx.legal]
  exact hc.1

include hw in
set_option maxHeartbeats 1000000 in
theorem joint_table_raw (hf : Fit F) :
    ∃ O : Space ℝ →ₗ[ℝ] Space ℝ →ₗ[ℝ] ℝ,
      (∀ x y, Same p.L x y → ∀ a, O x a = O y a) ∧
      (∀ x y, Same p.L x y → ∀ a, O a x = O a y) ∧
      (∀ x y, affine ℝ q x ∈ Mixed.Magnetic.allowed ℝ z w →
        affine ℝ r y ∈ Mixed.Magnetic.allowed ℝ v w →
        O x y = Mixed.Magnetic.Raw.joint p z v w (affine ℝ q x) (affine ℝ r y)) ∧
      ∀ x y, Visible M hz w q x → Visible M hv w r y →
        Patch.Separated M (face hz q x) (face hv r y) →
        O ((σ) x) ((σ) y) =
          Mixed.Magnetic.Raw.globalAt p M (Patch.union (face hz q x) (face hv r y)) := by
  obtain ⟨O,h₁,h₂,he⟩ := Mixed.Magnetic.Raw.exterior p q r hz hv hw
  refine ⟨O,h₁,h₂,he,fun x y hx hy hs => ?_⟩
  rw [he _ _ (visible_raw p hz hw q hf hx) (visible_raw p hv hw r hf hy),
    ← face_state_raw hz q x p hf hx.legal,← face_state_raw hv r y p hf hy.legal]
  exact Mixed.Magnetic.Raw.joint_read p hf hx.full.toPacked hy.full.toPacked hs hz hv hw
    (Projection.MarkStep.Top.own hx.full.internal (fun _ => rfl))
    (Projection.MarkStep.Top.own hy.full.internal (fun _ => rfl)) hx.clear hy.clear

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Folded
end
