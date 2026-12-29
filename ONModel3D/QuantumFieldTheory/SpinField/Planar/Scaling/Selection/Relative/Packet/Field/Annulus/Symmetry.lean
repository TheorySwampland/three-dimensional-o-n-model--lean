module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Reflected

/-! The radial measurement of a local observable intertwines
the physical and radial actions. This applies at the original
radius and passes to the finite group average. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus

open Critical MeasureTheory Filter Stress
open QFTInfra.Foundation (Point Config)
open Recovery.Letter.Restart.Symmetry (Signed Group3 spin_component)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped RealInnerProductSpace Topology Classical

variable {Q : FieldLaw 2} {Δ : ℝ}

open Recovery.Letter.Restart.Symmetry (point point_linear point_linear_apply matrix matrix_point)
open Stress.Multiple.Expansion.Window
open Meet.Restart.Tagged
open Stress.Shear.Net.Window (reflected radial)
open Stress.Shear.Net.Law (product_ae)
open Uniqueness.Rank.Radial.Wall.Read (atom equal_of_reads)

variable (s : Field.Radial.System Q Δ) (ho : Interaction.OrthogonalLaw (normalizedLaw Q))
open Annulus.Symmetry (action action_radial pull pull_local pull_reflected)

variable {r : Spacing} {H : Field 2 → ℝ}

theorem Local.read_transform (h : Local r H) (g : Group3) :
    (h.transform g).read s = action s ho g (h.read s) := by
  apply (action s ho g).symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply]
  apply equal_of_reads s.geometry.conformal
  intro w
  rw [LinearIsometryEquiv.inner_map_eq_flip,LinearIsometryEquiv.symm_symm,action_radial,
    real_inner_smul_right]
  unfold Local.read
  rw [← Radial.inward_inner,← Radial.inward_inner,← real_inner_smul_right,
    ← pull_reflected s ho,← pull_local s ho]
  exact (pull s ho g).inner_map_map _ _

theorem Local.vector_scalar (h : Local r H) :
    h.scalar.vector s = (Fintype.card Group3:ℝ)⁻¹ • ∑ g, (h.transform g).vector s := by
  apply Subtype.ext
  rw [Submodule.coe_smul_of_tower,Submodule.coe_sum]
  apply Lp.ext
  let F (g : Group3) := ((h.transform g).vector s).val
  have hf : (⇑(∑ g, F g)) =ᵐ[(normalizedLaw Q).toMeasure] ∑ g, H ∘ Omit.transform g :=
    (Lp.coeFn_finsetSum _ _).trans (eventuallyEq_sum fun g _ =>
      (h.transform g).represents s)
  refine (h.scalar.represents s).trans (Filter.EventuallyEq.symm ?_)
  refine (Lp.coeFn_smul _ _).trans ?_
  filter_upwards [hf] with ω hω
  change (Fintype.card Group3:ℝ)⁻¹ * (∑ g, F g) ω = _
  rw [hω,Finset.sum_apply]
  rfl

theorem Local.read_scalar (h : Local r H) :
    h.scalar.read s = (Fintype.card Group3:ℝ)⁻¹ • ∑ g, action s ho g (h.read s) := by
  unfold Local.read
  rw [h.vector_scalar s,map_smul,map_sum]
  exact congrArg (_ • ·) (Finset.sum_congr rfl fun g _ => h.read_transform s ho g)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus
end
