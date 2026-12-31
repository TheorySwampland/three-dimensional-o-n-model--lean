module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Bump
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Read.Limit

/-! Read the signed internal permutation law of the actual kernel from the full compact moments. -/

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
open FirstZero.Ball (RealWord)
open Letter.Packet.Field.Annulus.Symmetry (component)
open Uniqueness.Rank.Radial.Spin (product push product_invariant)

variable (s : Data Q K Δ) (ho : Interaction.OrthogonalLaw Q)
    {n : ℕ}

include s in
theorem smooth : Smooth K := by
  intro m l
  rw [← magneticExtension_spin K m l]
  exact s.conformal.smooth _ _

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
  rw [product_invariant (Recovery.Letter.Restart.Symmetry.spin g) ho]
  simp_rw [he]
  rw [integral_const_mul]
  rfl

include s in
theorem point_limit (l : Fin n → Fin 2) {x : Config 2 n} (hx : Function.Injective x) :
    Tendsto (fun k => RealWord Q l (Rotation.probes x k)) atTop (𝓝 (K n l x)) :=
  bump_limit s.moments (smooth s) l hx _ (Rotation.probes_bump x)

include s ho in
theorem kernel_sign (g : Internal) (l : Fin n → Fin 2) {x : Config 2 n}
    (hx : Function.Injective x) :
    K n l x = factor g l * K n (g.perm ∘ l) x := by
  refine tendsto_nhds_unique (point_limit s l hx)
    (((point_limit s (g.perm ∘ l) hx).const_mul (factor g l)).congr fun k => ?_)
  exact (word_sign ho g l _).symm

end Symmetry

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
