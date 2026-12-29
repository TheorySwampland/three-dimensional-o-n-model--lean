module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Move

/-! Use compact tests that avoid both the old and the new
puncture. Translation preserves the ambient norm and transports
the entire magnetic word with the same list of colors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical.Translation

open Critical Filter MeasureTheory Stress
open QFTInfra.Foundation (Point Config)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress.Multiple.Expansion.Window (Block)
open Stress.Shear.Net.Window (Atom raw unitTest unit_apply unit_interior unplace placed radial)
open Stress.Shear.Net.Law (localSpace_eq_punctured product_ae)
open Critical.Interaction (radius)
open scoped RealInnerProductSpace Topology Classical

variable {Q : FieldLaw 2} {Δ : ℝ} {r R : Spacing} {u : Point 2} {a : Block}
    (s : Field.Radial.System Q Δ)

structure Supported (r : Spacing) (u : Point 2) (a : Block) : Prop where
  compact : ∀ i, HasCompactSupport ⇑(a.f i)
  origin : ∀ i, 0 ∉ tsupport ⇑(a.f i)
  offset : ∀ i, -u ∉ tsupport ⇑(a.f i)
  inside : ∀ i y, y ∈ tsupport ⇑(a.f i) → radius y < r.val

def test (u : Point 2) (f : RealTest) : RealTest := SchwartzMap.compSubConstCLM ℝ u f

theorem test_support (u : Point 2) (f : RealTest) {x : Point 2} (hx : x ∈ tsupport ⇑(test u f)) :
    x-u ∈ tsupport ⇑f :=
  tsupport_comp_subset_preimage ⇑f (continuous_id.sub (continuous_const (y := u))) hx

def shift (u : Point 2) : Field.Radial.Ambient Q →ₗᵢ[ℝ] Field.Radial.Ambient Q :=
  Lp.compMeasurePreservingₗᵢ ℝ (move u) (move_preserving s.normalized u)

theorem shift_raw (u : Point 2) (a : Block) :
    shift s u (raw s.regular.products a) = raw s.regular.products (a.map (test u)) := by
  have hp := move_preserving s.normalized u
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving _ hp).trans ?_
  filter_upwards [hp.quasiMeasurePreserving.ae (product_ae s.regular.products a.tests),
    product_ae s.regular.products (a.map (test u)).tests] with ω h₁ h₂
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  refine Finset.prod_congr rfl fun i _ => ?_
  exact congrArg ω (SchwartzMap.ext fun _ => rfl)

theorem shift_vector {H : Field 2 → ℝ} (h : Local r H) (h' : Local R (H ∘ move u)) :
    shift s u (h.vector s).val = (h'.vector s).val := by
  have hp := move_preserving s.normalized u
  apply Lp.ext
  exact (Lp.coeFn_compMeasurePreserving _ hp).trans
    ((hp.quasiMeasurePreserving.ae_eq_comp (h.represents s)).trans (h'.represents s).symm)

theorem shift_inner (Δ : ℝ) (R : Spacing) (u : Point 2) (f : RealTest) (x : Point 2) :
    unitTest Δ R 0 (test u f) (x + R.val⁻¹ • u) = unitTest Δ R 0 f x := by
  rw [unit_apply,unit_apply,smul_add,smul_inv_smul₀ R.property.ne',add_zero,add_zero]
  change (R.val^(Δ-3))⁻¹ * f (R.val • x + u - u) = _
  rw [add_sub_cancel_right]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical.Translation
end
