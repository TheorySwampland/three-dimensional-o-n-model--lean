module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Window

/-! Pulling an exterior trial back along the field action
changes each of its spin labels and rotates its window. The
same Hilbert isometry acts on interior observables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry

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

def outside (Δ : ℝ) (r : Spacing) (w : Word) := (w.block.invert Δ).place Δ r 0

theorem outer_entry (g : Group3) (r : Spacing) (w : Word) (i : Fin w.n) :
    Omit.spatial g.1 (Omit.internal g.2 ((outside Δ r w).tests i)) =
      g.2.sign (w.l i) • (outside Δ r (rotated g w)).tests i :=
  test_component Δ r g w i

include ho in
theorem reflected_ae (g : Group3) (r : Spacing) (w : Word) :
    ∀ᵐ ω ∂(normalizedLaw Q).toMeasure,
      (reflected s.regular.products Δ 0 r (atom w)) (Omit.transform g ω) =
      factor g.2 w.l * (reflected s.regular.products Δ 0 r (atom (rotated g w))) ω := by
  have hm := transform_ae s.normalized ho g
  filter_upwards [hm.quasiMeasurePreserving.ae
    (product_ae s.regular.products (outside Δ r w).tests),
    product_ae s.regular.products (outside Δ r (rotated g w)).tests] with ω h₁ h₂
  refine h₁.trans (Eq.trans ?_ (congrArg (factor g.2 w.l * ·) h₂.symm))
  change (∏ i : Fin w.n, Omit.transform g ω ((outside Δ r w).tests i)) =
    (∏ i, g.2.sign (w.l i)) * ∏ i : Fin w.n, ω ((outside Δ r (rotated g w)).tests i)
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact (congrArg ω (outer_entry (Δ := Δ) g r w i)).trans (map_smul ω _ _)

def pull (g : Group3) : Field.Radial.Ambient Q →ₗᵢ[ℝ] Field.Radial.Ambient Q :=
  Lp.compMeasurePreservingₗᵢ ℝ (Omit.transform g) (transform_ae s.normalized ho g)

theorem pull_reflected (g : Group3) (r : Spacing) (w : Word) :
    pull s ho g (reflected s.regular.products Δ 0 r (atom w)) =
      factor g.2 w.l • reflected s.regular.products Δ 0 r (atom (rotated g w)) := by
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving _ (transform_ae s.normalized ho g)).trans ?_
  refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm
  exact reflected_ae s ho g r w

theorem pull_local {r : Spacing} {H : Field 2 → ℝ} (h : Local r H) (g : Group3) :
    pull s ho g (h.vector s).val = ((h.transform g).vector s).val := by
  have hm := transform_ae s.normalized ho g
  apply Lp.ext
  exact (Lp.coeFn_compMeasurePreserving _ hm).trans
    ((hm.quasiMeasurePreserving.ae_eq_comp (h.represents s)).trans
    ((h.transform g).represents s).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry
end
