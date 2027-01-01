module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Raw.Similarity

/-! Change the leg units of a printed local state using only the basic kernel symmetry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Top.Raw

open Finset Network Network.Flow Network.Flow.Mark
open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open scoped Classical
open Registration
open Registration.Arm (Anchor)
open Mixed (Graph)

variable {κ : Type} [Fintype κ] {F F' : Frame κ} {b : Book κ}
    {o : F.Tables} {l : Grade.Gain F o} {η : Wide} {A C Δ u : ℝ}
    {U : Atlas.Space} {w y : Family} {M : Model F} {K : ℝ} {ρ t : Spacing}

open Mixed.Terminal (Same Smaller chart edit magnify law_changes)

theorem exchange (p : Grade.Raw l b η C A Δ) (hf : Fit F)
    (hw : Legal F.protect F.ratio.val w.2) (h : Bonds w y) (Y : Space ℝ) :
    factor p.δ w * p.L (Y * b.state p.L p.D F y) =
      factor p.δ y * p.L (Y * b.state p.L p.D F w) := by
  obtain ⟨f,hf',rfl⟩ := h.chart_eq hf hw
  have he := (law_changes p.K p.δ f).state b p.D hf hf' hw Y
  change p.L (Y * b.state p.L p.D F w) = p.L (Y * _) at he
  rw [mul_smul_comm,map_smul,smul_eq_mul] at he
  rw [cost _ w f,he,mul_assoc]
  rfl

theorem transfer (p : Grade.Raw l b η C A Δ) (hf : Fit F)
    (he : F'.ends = b.ends) (hp : F.protect = F'.protect)
    (hr : F.ratio.val = F'.ratio.val) (z : Anchor U) (ρ : Spacing)
    (hw : Legal F'.protect F'.ratio.val w.2) (h : Bonds w y) (k : κ) :
    factor p.δ w * p.L ((Footprint.realize z ρ y).state z.pole b p.L p.D F *
      b.rear ℝ (z.center,ρ) k) = factor p.δ y * top F' p.L (b.state p.L p.D F' w) k := by
  have hw' : Legal F.protect F.ratio.val w.2 := by rwa [hp,hr]
  have hy : Legal F.protect F.ratio.val y.2 := by
    obtain ⟨_,hh,rfl⟩ := h.chart_eq hf hw'
    exact hh.legal hf.one hw'
  have eq : b.state p.L p.D F w = b.state p.L p.D F' w := by
    unfold Book.state Book.code
    rw [hp,show F.ratio = F'.ratio from Subtype.ext hr]
  have hs : Similar p.L := Grade.Raw.law_similar p.exchangeable p.conformal
  rw [anchor p hf z ρ hy,mul_comm _ (b.rear ..),← Book.affine_rear,← map_mul,hs,
    exchange p hf hw' h,eq,Book.rear_unit p.L he]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Top.Raw
end
