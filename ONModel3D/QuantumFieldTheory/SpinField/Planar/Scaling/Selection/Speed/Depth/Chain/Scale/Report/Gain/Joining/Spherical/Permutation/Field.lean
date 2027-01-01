module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Symmetry.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Permutation.Window

/-! Identify the finite group action on reflected tests and inward observations. -/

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
open Stress.Multiple.Expansion.Window
open Meet.Restart.Tagged
open Stress.Shear.Net.Window (reflected radial)
open Stress.Shear.Net.Law (product_ae)
open Uniqueness.Rank.Radial.Wall.Read (atom)
open Letter.Packet.Field.Annulus.Symmetry (rotated outside outer_entry)

variable (s : Data Q K Δ) (ho : SignedLaw Q)

include ho in
theorem reflected_ae (g : Group3) (r : Spacing) (w : Word) :
    ∀ᵐ ω ∂Q.toMeasure,
      (reflected s.products Δ 0 r (atom w)) (Omit.transform g ω) =
      factor g.2 w.l * (reflected s.products Δ 0 r (atom (rotated g w))) ω := by
  have hm := ho.transform_ae s.covariance g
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
  Lp.compMeasurePreservingₗᵢ ℝ (Omit.transform g) (ho.transform_ae s.covariance g)

theorem pull_reflected (g : Group3) (r : Spacing) (w : Word) :
    pull s ho g (reflected s.products Δ 0 r (atom w)) =
      factor g.2 w.l • reflected s.products Δ 0 r (atom (rotated g w)) := by
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving _ (ho.transform_ae s.covariance g)).trans ?_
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

end Permutation

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
