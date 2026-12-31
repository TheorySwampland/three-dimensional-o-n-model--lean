module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Symmetry.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Heat.Reading

/-! Constants are fixed by the full group. Invariance and centering of local observations pass to their radial readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

namespace Symmetry

open Filter
open Recovery.Letter.Restart.Symmetry (Signed Group3 spin_component)
open Letter.Packet.Field.Annulus.Symmetry (Internal factor)
open scoped Topology Classical
open Letter.Packet.Field (transform_ae)
open Letter.Packet.Field.Annulus (Local)
open Meet.Restart.Tagged

variable (s : Data Q K Δ) (ho : Interaction.OrthogonalLaw Q)


theorem vacuum_fixed : vacuum K Δ ∈ fixed s ho := by
  intro g
  let r : Spacing := ⟨1,one_pos⟩
  let P : Inner Q 0 r := ⟨_,Law.constant_mem Q 0 _⟩
  have ht := transform_ae s.covariance ho g
  have he : pull s ho g P.val = P.val := by
    apply Lp.ext
    refine (Lp.coeFn_compMeasurePreserving _ ht).trans ?_
    exact (ht.quasiMeasurePreserving.ae_eq_comp (Law.constant_ae Q)).trans
      (Filter.EventuallyEq.symm (Law.constant_ae Q))
  rw [← constant_image s r P rfl]
  exact (inward_action s ho g P P he).symm

theorem local_fixed {G : Reference.Source} (hg : Reference.Generates G Q)
    {r : Spacing} {H : Field 2 → ℝ} (h : Local r H)
    (hi : ∀ g, H ∘ Omit.transform g =ᵐ[Q.toMeasure] H) :
    Heat.read s hg h ∈ fixed s ho := by
  intro g
  have ht := transform_ae s.covariance ho g
  refine (inward_action s ho g (Heat.vector hg h) (Heat.vector hg h) ?_).symm
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving _ ht).trans ?_
  exact (ht.quasiMeasurePreserving.ae_eq_comp (Heat.represents hg h)).trans
    ((hi g).trans (Heat.represents hg h).symm)

theorem local_mean {G : Reference.Source} (hg : Reference.Generates G Q)
    {r : Spacing} {H : Field 2 → ℝ} (h : Local r H) :
    ⟪Heat.read s hg h,vacuum K Δ⟫ = ∫ ω, H ω ∂Q.toMeasure := by
  rw [Heat.read,inner_mean]
  exact integral_congr_ae (Heat.represents hg h)

end Symmetry

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
