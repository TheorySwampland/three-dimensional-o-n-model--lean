module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Physical.Translation.Slot

/-! The second excision is performed on the already punctured
word. Its supports only get smaller, and the ordinary magnetic
products converge together in the physical Hilbert space. -/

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

open Stress.Shear.Net.Law (color excise color_tendsto approximates_excise excise_support
  excise_compact excise_avoids)

theorem dense (u : Point 2) (r : Spacing)
    (L : Field.Radial.Ambient Q →L[ℝ] ℝ)
    (hL : ∀ a, Supported r u a → L (raw s.regular.products a) = 0) :
    Field.Radial.interior Q 0 r ≤ L.ker := by
  rw [Field.Radial.interior,localSpace_eq_punctured s.regular s.moments]
  refine Submodule.topologicalClosure_minimal _ ?_ L.isClosed_ker
  refine Submodule.span_le.mpr ?_
  rintro X ⟨n,l,f,hf,hX⟩
  have he : X = color s.regular.products l f := by
    apply Lp.ext
    filter_upwards [hX,product_ae s.regular.products (fun i => componentTest (N := 2)
      (l i) (f i))] with ω h₁ h₂
    exact h₁.trans h₂.symm
  rw [he]
  let g (j : ℕ) (i : Fin n) := excise (-u) j (f i) (hf i).1
  have h := color_tendsto s.regular.products s.moments l
    (g := g) (f := f) (x := -u) (fun i => approximates_excise (hf i).1)
  refine L.isClosed_ker.mem_of_tendsto h (Eventually.of_forall fun j => ?_)
  refine LinearMap.mem_ker.mpr (hL ⟨n,l,g j⟩ ?_)
  refine ⟨fun i => excise_compact (-u) j (f i) (hf i).1,fun i h₀ => (hf i).2.1
    (excise_support (-u) j (f i) (hf i).1 h₀),fun i => excise_avoids (-u) j (f i) (hf i).1,fun i x hx => ?_⟩
  have ht := (hf i).2.2 x (excise_support (-u) j (f i) (hf i).1 hx)
  rwa [sub_zero] at ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical.Translation
end
