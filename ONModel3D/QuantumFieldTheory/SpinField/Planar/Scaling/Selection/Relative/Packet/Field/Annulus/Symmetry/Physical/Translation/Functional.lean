module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Physical.Translation.Slot
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! A continuous extension of one scalar radial reading lets
us test translation on the ambient Hilbert space. On each
normalized block it agrees with the window packet. -/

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

open Stress.Shear.Net.Window (Interior placed_total)

def Represents (R : Spacing) (b : space Q Δ)
    (L : Field.Radial.Ambient Q →L[ℝ] ℝ) : Prop :=
  ∀ v : Field.Radial.interior Q 0 R, L v.val = ⟪b,Field.Radial.inward s 0 R v⟫

theorem exists_extension (R : Spacing) (b : space Q Δ) :
    ∃ L, Represents s R b L := by
  obtain ⟨L,h,_⟩ := exists_extension_norm_eq (Field.Radial.interior Q 0 R)
    ((innerSL ℝ b).comp (Field.Radial.inward s 0 R))
  exact ⟨L,h⟩

variable {b : space Q Δ} {L : Field.Radial.Ambient Q →L[ℝ] ℝ}

theorem represents_atom (hL : Represents s R b L) (a : Atom) :
    L (Stress.Shear.Net.Window.placed s.regular.products Δ 0 R a) = ⟪b,radial (normalizedKernel Q) Δ a.val⟫ := by
  have hv : Stress.Shear.Net.Window.placed s.regular.products Δ 0 R a ∈ Field.Radial.interior Q 0 R := by
    rw [Field.Radial.interior,placed_total s.regular s.moments Δ]
    exact subset_closure (Submodule.subset_span (Set.mem_range_self a))
  exact (hL ⟨_,hv⟩).trans (congrArg (fun w => ⟪b,w⟫)
    (Field.Radial.inward_single s 0 R ⟨_,hv⟩ a rfl))

theorem represents_raw (hL : Represents s R b L) (a : Block)
    (ha : Interior (a.map (unitTest Δ R 0))) :
    L (raw s.regular.products a) =
      ⟪b,radial (normalizedKernel Q) Δ (a.map (unitTest Δ R 0))⟫ := by
  have he := represents_atom s hL ⟨_,ha⟩
  change L (raw _ ((a.map (unitTest Δ R 0)).place Δ R 0)) = _ at he
  rwa [unplace] at he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical.Translation
end
