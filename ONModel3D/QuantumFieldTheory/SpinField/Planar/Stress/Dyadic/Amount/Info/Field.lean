module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Animal.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Variation

/-!
# Conditional block fields used by the exploration

The current law updates the unassigned blocks and keeps their exterior.
A single-block reading can be compared using the mean of a cost that
becomes known when its four-neighborhood is exposed. The state space
may include the entire lattice configuration.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Probe

open MeasureTheory Critical NonGaussian Filter
open Gap.Report (Test)

variable {Ω : Type} [MeasurableSpace Ω]

/-- Equality of the spins of one block, with a measurable way to replace it. -/
structure Blocks (Ω : Type) [MeasurableSpace Ω] where
  agree : Site → Ω → Ω → Prop
  equiv : ∀ v, Equivalence (agree v)
  write : Site → Ω → Ω → Ω
  measurable : ∀ v x, Measurable (write v x)
  same : ∀ v x y, agree v (write v x y) y
  other : ∀ v x y z, z ≠ v → agree z (write v x y) x
  depends : ∀ v x y z, agree v y z → write v x y = write v x z

namespace Blocks

variable (B : Blocks Ω)

def fixed (V : Finset Site) (x y : Ω) : Prop :=
  ∀ v ∉ V, B.agree v x y

def uses (A : Finset Site) (f : Ω → ℝ) : Prop :=
  ∀ x y, (∀ v ∈ A, B.agree v x y) → f x = f y

theorem fixed_self (V : Finset Site) (x : Ω) : B.fixed V x x :=
  fun v _ => (B.equiv v).refl _

theorem write_fixed {V : Finset Site} {v : Site} (hv : v ∈ V) (x y : Ω) :
    B.fixed V (B.write v x y) x :=
  fun u hu => B.other _ _ _ u (fun h => hu (h.symm ▸ hv))

theorem write_agree (v : Site) (x y z : Ω) :
    B.agree v (B.write v x z) (B.write v y z) :=
  (B.equiv v).trans (B.same ..) ((B.equiv v).symm (B.same ..))

end Blocks

/-- Conditional laws and one-block comparison on the initial set of
candidates V₀. All laws refer to a single observed report. -/
structure World (Ω : Type) [MeasurableSpace Ω] (V₀ : Finset Site) extends Blocks Ω where
  law : Finset Site → Ω → ProbabilityMeasure Ω
  stay : ∀ V x, ∀ᵐ y ∂(law V x).toMeasure, toBlocks.fixed V y x
  congr : ∀ {V x y}, toBlocks.fixed V x y → law V x = law V y
  test : ∀ V {f : Ω → ℝ} {A}, Test f A →
    Test (fun x => ∫ y, f y ∂(law V x).toMeasure) A
  tower : ∀ {U V}, U ⊆ V → ∀ x {f : Ω → ℝ} {A}, Test f A →
    (∫ y, ∫ z, f z ∂(law U y).toMeasure ∂(law V x).toMeasure) =
      ∫ y, f y ∂(law V x).toMeasure
  boundary : ∀ {V : Finset Site} {x y : Ω},
    (∀ u ∉ V, (∃ v ∈ V, ‖u-v‖ ≤ 1) → agree u x y) →
    ∀ {f : Ω → ℝ} {A}, Test f A → toBlocks.uses V f →
      (∫ z, f z ∂(law V x).toMeasure) = ∫ z, f z ∂(law V y).toMeasure
  score : Site → Ω → ℝ
  managed : ∀ v, Test (score v) 1
  positive : ∀ v x, 0 ≤ score v x
  known : ∀ v x y, (∀ u, ‖u-v‖ ≤ 4 → agree u x y) → score v x = score v y
  probe : ∀ {v V x y}, v ∈ V₀ → v ∈ V →
    (∀ u ∉ V, ‖u-v‖ ≤ 3 → agree u x y) →
    ∀ {g : Ω → ℝ} {D}, Test g D → (∀ z w, agree v z w → g z = g w) →
      (∫ z, g z ∂(law V x).toMeasure) - (∫ w, g w ∂(law V y).toMeasure) ≤
        D * (2 * ((∫ z, score v z ∂(law V x).toMeasure) +
          ∫ w, score v w ∂(law V y).toMeasure))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Probe
end
