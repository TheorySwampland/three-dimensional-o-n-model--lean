module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Continuity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Transfer.Row

/-! One magnetic projection coefficient for both colors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Response

namespace Block

open Critical MeasureTheory Filter Reference
open Recovery.Letter Recovery.Layer.Match
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical

open Selection.Letter.Packet.Field
open Recovery.Letter.Restart.Symmetry (Group3)

def High (μ : FieldLaw 2) (h p : ℝ) (X : Sphere.Row) : Prop :=
  ∀ s : Spacing, s.val ≤ 1 →
    Sphere.form μ h s (X.anchor h) (X.anchor h) ≤ s.val^(2*p) * Sphere.Row.pair μ X X

variable {A : Type} [Fintype A]

def Marks (P : Reader (A × Tag.Bits)) (j : Fin 2) (X : Sphere.Row) : Prop :=
  X.localCell ∧ ∀ ω, (P.law ω).mean (Tag.mark j) = X.apply ω

def Profile (μ : FieldLaw 2) (h p : ℝ)
    (φ : Group3 →* Equiv.Perm (A × Tag.Bits)) (U : Reader (A × Tag.Bits))
    (δ lo hi M : ℝ) : Prop :=
  ∀ P Q, FiniteReadout φ P → FiniteReadout φ Q → Near μ U δ P → Near μ U δ Q →
    ∃ x ∈ Set.Icc lo hi, ∃ y ∈ Set.Icc lo hi, ∀ j : Fin 2,
      ∃ X Y Z : Sphere.Row, Marks P j X ∧ Marks Q j Y ∧ Marks U j Z ∧
        (x-y)^2 ≤ M * Sphere.Row.pair μ (Sphere.remainder X Y 1) (Sphere.remainder X Y 1) ∧
        High μ h p (Sphere.remainder X Y (x/y)) ∧ High μ h p (Sphere.remainder Y Z y)

theorem marks {P : Reader (A × Tag.Bits)} (h : Transfer.Windowed P) (j : Fin 2) :
    ∃ X, Marks P j X := h.mean (Tag.mark j)

end Block

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Response
end
