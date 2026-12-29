module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Physical.Translation.Functional
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Physical.Path

/-! Normalize both placements in the same sphere. The radial
margin provides the strict room for the whole straight-line
path of each configuration with nonzero window mass. -/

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

open Stress.Shear.Net.Window (Interior unit_support mass)
open Stress.Geometry (interaction_radius radius_smul)

theorem radius_le (hu : r.val + radius u ≤ R.val) : r.val ≤ R.val :=
  (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans hu

theorem offset_inside (hu : r.val + radius u ≤ R.val) {x : Point 2}
    (hx : radius (x-u) < r.val) : radius x < R.val := by
  have he := triangle (x-u) u
  rw [sub_add_cancel] at he
  exact he.trans_lt ((add_lt_add_left hx _).trans_le hu)

theorem interior (Δ : ℝ) (ha : Supported r u a) (hu : r.val + radius u ≤ R.val) :
    Interior (a.map (unitTest Δ R 0)) := by
  refine unit_interior Δ a (fun i => ⟨ha.compact i,ha.origin i,fun x hx => ?_⟩)
  rw [sub_zero]
  exact (ha.inside i x hx).trans_le (radius_le hu)

theorem interior_move (Δ : ℝ) (ha : Supported r u a) (hu : r.val + radius u ≤ R.val) :
    Interior ((a.map (test u)).map (unitTest Δ R 0)) := by
  refine unit_interior Δ _ (fun i => ⟨(ha.compact i).comp_homeomorph (Homeomorph.subRight u),
    fun h => ha.offset i ?_,fun x hx => ?_⟩)
  · simpa only [zero_sub] using test_support u (a.f i) h
  rw [sub_zero]
  exact offset_inside hu (ha.inside i _ (test_support u (a.f i) hx))

theorem margin (Δ : ℝ) (ha : Supported r u a) (hu : r.val + radius u ≤ R.val)
    {x : Config 2 a.n} (hx : mass (unitTest Δ R 0 ∘ a.f) x ≠ 0) (i : Fin a.n) :
    radius (x i) + radius (R.val⁻¹ • u) < 1 := by
  have hw := unit_support Δ R 0 (a.f i) (subset_tsupport _
    (Finset.prod_ne_zero_iff.mp hx i (Finset.mem_univ i)))
  have hi := ha.inside i _ hw
  simp only [add_zero,interaction_radius,radius_smul R.property.le] at hi
  apply (mul_lt_mul_iff_right₀ R.property).mp
  rw [mul_add,interaction_radius,interaction_radius,radius_smul (inv_nonneg.mpr R.property.le),
    mul_inv_cancel_left₀ R.property.ne',mul_one,← interaction_radius u]
  exact (add_lt_add_left hi _).trans_le hu

theorem mass_move (Δ : ℝ) (R : Spacing) (u : Point 2) (a : Block) (x : Config 2 a.n) :
    mass (unitTest Δ R 0 ∘ (test u ∘ a.f)) (x + fun _ => R.val⁻¹ • u) =
      mass (unitTest Δ R 0 ∘ a.f) x :=
  Finset.prod_congr rfl fun i _ => shift_inner Δ R u (a.f i) (x i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical.Translation
end
