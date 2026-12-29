module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Physical.Translation.Dense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Physical.Translation.Pair

/-! A translated inner observable and the original one have
the same pairing with every primary at a common buffered radius.
The displacement may be any real vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus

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

open Stress.Insertion.Radial (Lowest)
open Annulus.Symmetry.Physical.Translation (offset_inside shift shift_vector radius_le
  exists_extension dense test_pair)
variable {H : Field 2 → ℝ} {b : space Q Δ}

theorem Local.translate (h : Local r H) (u : Point 2) (hu : r.val + radius u ≤ R.val) :
    Local R (H ∘ move u) := by
  refine ⟨h.inside.comp (move_info u fun _ hx => offset_inside hu hx),?_⟩
  obtain ⟨C,hC⟩ := h.bounded
  exact ⟨C,fun ω => hC (move u ω)⟩

theorem Local.read_translate (h : Local r H) (u : Point 2) (hu : r.val + radius u ≤ R.val)
    (hb : Lowest b) :
    ⟪b,(h.translate u hu).read s⟫ = ⟪b,(h.enlarge (radius_le hu)).read s⟫ := by
  obtain ⟨L,hL⟩ := exists_extension s R b
  let T := L.comp (shift s u).toContinuousLinearMap - L
  have hd : Field.Radial.interior Q 0 r ≤ T.ker :=
    dense s u r T fun _ ha => sub_eq_zero.mpr (test_pair s hL hb ha hu)
  have hx : L (shift s u (h.vector s).val) - L (h.vector s).val = 0 :=
    hd (h.vector s).property
  rw [shift_vector s h (h.translate u hu)] at hx
  unfold Local.read
  rw [← hL,← hL]
  exact sub_eq_zero.mp hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus
end
