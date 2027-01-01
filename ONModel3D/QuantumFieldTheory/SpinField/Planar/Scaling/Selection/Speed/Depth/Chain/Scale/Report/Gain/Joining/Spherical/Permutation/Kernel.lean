module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Symmetry.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Symmetry.Law

/-! Read the internal signs of the moving kernel from the finite group of signed color permutations. -/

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

open Symmetry (point_limit)

open Filter
open Recovery.Letter.Restart.Symmetry (Signed Group3 spin_component)
open Letter.Packet.Field.Annulus.Symmetry (Internal factor)
open scoped Topology Classical
open FirstZero.Ball (RealWord)
open Letter.Packet.Field.Annulus.Symmetry (component)
open Uniqueness.Rank.Radial.Spin (product push)

variable (s : Data Q K Δ) (ho : SignedLaw Q)
    {n : ℕ}

include ho in
theorem word_sign (g : Internal) (l : Fin n → Fin 2) (f : Fin n → RealTest) :
    RealWord Q l f =
      factor g l * RealWord Q (g.perm ∘ l) f := by
  have he (ω : Field 2) :
      product (ω.comp (push (Recovery.Letter.Restart.Symmetry.spin g))) l f =
        factor g l * product ω (g.perm ∘ l) f := by
    unfold product factor
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact (congrArg ω (component g (l i) (f i))).trans (map_smul ω _ _)
  have hp := ho.preserving g
  have hm : Continuous (fun ω : Field 2 => product ω l f) :=
    continuous_finsetProd _ fun _ _ => continuous_eval_const _
  change (∫ ω, product ω l f ∂Q.toMeasure) = _
  conv_lhs => rw [← hp.map_eq,integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable]
  change (∫ ω, product (ω.comp (push (Recovery.Letter.Restart.Symmetry.spin g))) l f
    ∂Q.toMeasure) = _
  simp_rw [he]
  rw [integral_const_mul]
  rfl

include s ho in
theorem kernel_sign (g : Internal) (l : Fin n → Fin 2) {x : Config 2 n}
    (hx : Function.Injective x) :
    K n l x = factor g l * K n (g.perm ∘ l) x := by
  refine tendsto_nhds_unique (point_limit s l hx)
    (((point_limit s (g.perm ∘ l) hx).const_mul (factor g l)).congr fun k => ?_)
  exact (word_sign ho g l _).symm

end Permutation

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
