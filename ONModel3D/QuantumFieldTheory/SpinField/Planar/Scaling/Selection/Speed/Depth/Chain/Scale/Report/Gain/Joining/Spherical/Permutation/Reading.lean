module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Symmetry.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Permutation.Field

/-! Recover vacuum and fixed localized readings under the signed-permutation action. -/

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

namespace Permutation

open Filter
open Recovery.Letter.Restart.Symmetry (Signed Group3 spin_component)
open Letter.Packet.Field.Annulus.Symmetry (Internal factor)
open scoped Topology Classical
open Letter.Packet.Field.Annulus (Local)
open Meet.Restart.Tagged

variable (s : Data Q K Δ) (ho : SignedLaw Q)

theorem vacuum_fixed : vacuum K Δ ∈ fixed s ho := by
  intro g
  let r : Spacing := ⟨1,one_pos⟩
  let P : Inner Q 0 r := ⟨_,Law.constant_mem Q 0 _⟩
  have ht := ho.transform_ae s.covariance g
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
  have ht := ho.transform_ae s.covariance g
  refine (inward_action s ho g (Heat.vector hg h) (Heat.vector hg h) ?_).symm
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving _ ht).trans ?_
  exact (ht.quasiMeasurePreserving.ae_eq_comp (Heat.represents hg h)).trans
    ((hi g).trans (Heat.represents hg h).symm)

end Permutation

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
