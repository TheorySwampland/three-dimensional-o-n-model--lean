module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Symmetry.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Reflected

/-! Pullback of the whole field agrees on all reflected tests, so the physical inward map respects the signed-permutation action. -/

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
open Stress.Multiple.Expansion.Window
open Meet.Restart.Tagged
open Letter.Packet.Field (transform_ae)
open Stress.Shear.Net.Window (reflected radial)
open Stress.Shear.Net.Law (product_ae)
open Uniqueness.Rank.Radial.Wall.Read (atom)
open Letter.Packet.Field.Annulus.Symmetry (rotated outside outer_entry)

variable (s : Data Q K Δ) (ho : Interaction.OrthogonalLaw Q)


include ho in
theorem reflected_ae (g : Group3) (r : Spacing) (w : Word) :
    ∀ᵐ ω ∂Q.toMeasure,
      (reflected s.products Δ 0 r (atom w)) (Omit.transform g ω) =
      factor g.2 w.l * (reflected s.products Δ 0 r (atom (rotated g w))) ω := by
  have hm := transform_ae s.covariance ho g
  filter_upwards [hm.quasiMeasurePreserving.ae
    (product_ae s.products (outside Δ r w).tests),
    product_ae s.products (outside Δ r (rotated g w)).tests] with ω h₁ h₂
  refine h₁.trans (Eq.trans ?_ (congrArg (factor g.2 w.l * ·) h₂.symm))
  change (∏ i : Fin w.n, Omit.transform g ω ((outside Δ r w).tests i)) =
    (∏ i, g.2.sign (w.l i)) * ∏ i : Fin w.n, ω ((outside Δ r (rotated g w)).tests i)
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact (congrArg ω (outer_entry (Δ := Δ) g r w i)).trans (map_smul ω _ _)

def pull (g : Group3) : Ambient Q →ₗᵢ[ℝ] Ambient Q :=
  Lp.compMeasurePreservingₗᵢ ℝ (Omit.transform g) (transform_ae s.covariance ho g)

theorem pull_reflected (g : Group3) (r : Spacing) (w : Word) :
    pull s ho g (reflected s.products Δ 0 r (atom w)) =
      factor g.2 w.l • reflected s.products Δ 0 r (atom (rotated g w)) := by
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving _ (transform_ae s.covariance ho g)).trans ?_
  refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm
  exact reflected_ae s ho g r w

theorem inward_action (g : Group3) {r : Spacing} (P F : Inner Q 0 r)
    (he : pull s ho g P.val = F.val) :
    inward s 0 r F = action s ho g (inward s 0 r P) := by
  apply (action s ho g).symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply]
  apply equal_of_reads s.conformal
  intro w
  rw [LinearIsometryEquiv.inner_map_eq_flip,LinearIsometryEquiv.symm_symm,action_radial,
    real_inner_smul_right,← inward_inner,← inward_inner,← real_inner_smul_right,
    ← pull_reflected s ho,← he]
  exact (pull s ho g).inner_map_map _ _

end Symmetry

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
