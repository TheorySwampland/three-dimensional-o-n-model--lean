module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Commutator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Correction.Weight

/-! The centered estimate used on the large panel before moving the smaller test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Shift

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open Reference
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (extract)
open Meet.Taylor (table)
open UniqueCFT.Report (Law)
open Actual.Update (Layers)
open scoped Classical

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {q : Letters A}
    {s k r n N M : ℕ} {v : Site} {d D c B δ : ℝ} {H : ℕ → Layers A}

def outer (M : ℕ) (y : Word A M) :=
  Meet.Reading.project (Finset.sdiff_subset : box M \ box (M/4) ⊆ box M) y

def Centered (q : Letters A) (hq : ∀ S y, 0 < entries q S y)
    (U : Reference.Expansion ℕ A X) (s k : ℕ) (x : X)
    (M : ℕ) (H : ℕ → Layers A) (r : ℕ) (δ : ℝ) : Prop :=
  ∀ D ≥ (1:ℝ), ∀ g : Word A (M/2) → Direction,
    BoundedJet (table q hq (box (M/2))) k r D g →
    let p := table q hq (box M)
    |coeff k (reading p (relative q U s x (box M))
      (centeredTest p (outer M) (Marginal.weight H M)
        (g ∘ extract (Nat.div_le_self M 2))))| ≤ D * δ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Shift
end
