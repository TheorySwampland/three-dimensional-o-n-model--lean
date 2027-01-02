module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Recorded

/-! Read the same finite insertion on two actual panels and translate the small argument by the measured displacement. All auxiliary marks lie on one common measured box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel

open Filter Finset MeasureTheory NonGaussian Reference Asymptotics
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Critical
open Meet (window PositiveScale)
open Meet.Reading (positive Hilbert)
open Recovery.Layer.Band.Tree (combine le_combine)
open Chain.Scale.Report.Gain.Carrier.Balance (display)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Selection.Letter.Packet.Field (Model)
open Actual.Ancestor
open Actual.Ancestor.Shift.Scale (radius)
open Actual.Ancestor.Coordinate.Center (Native)
open Actual.Jet (Fields Laws)
open Real (exp)
open scoped Classical RealInnerProductSpace Topology

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
    {g l : Filter ℕ} {w α : ℕ → ℝ} {Z : ℕ → Letters A} {D : Detector A X}
    {κ : ℝ} {hκ : 0 < κ} {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Update.Layers A}
    {S j : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}
    {I : Type} [Fintype I] {p : Potential.Profile v g w Z D hκ r f S χ}
    {B : OrthonormalBasis I ℝ X}

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

open WordJet (testNorm Direction)
open PowerSeries (coeff C)
open Potential
open Actual.Ancestor.Insert (before after)
open Reverse (Test)


open Shift.Scale (factor)
open Posterior (Envelope crop)
open Actual.Ancestor.Insert (Measured tolerance pair)
open Advance (panel_read)
open Recovery.Letter (Word)


open Meet.Reading (project)

def Rebased (l : Filter ℕ) (α : ℕ → ℝ) (j : ℕ → ℕ) (d : Directions p B)
    (δ : ℕ → X) : Prop :=
  ∀ b q M : ℕ, ∀ᶠ k in atTop, ∀ᶠ s in l, ∀ n ≤ radius α b s,
    ∀ (hn : n ≤ S (j s)) (hn' : n ≤ S (j s+1)), ∀ {u : ℕ} (hu : u ≤ n),
    window α s ^ 2 ≤ u → (u:ℝ) ≤ window α s ^ q →
    ∀ T : Finset Site, T.card ≤ b → ∀ hT : box u ∪ T ⊆ box n,
    ∀ f : (↥(box u ∪ T) → A) → ℝ, (∀ z, |f z| ≤ 1) →
    ∀ x, ‖x‖ ≤ α s → ∀ i : I,
      let F := f ∘ project hT
      let V := fun t y => crop hu (Cell.value hκ p.lower (d.columnAt (B i)) t y (p.R t) u)
      |(∑ a ∈ range (k+1), coeff a (pair
        (panel_read hκ p.lower p.F (j s+1) x (p.R (j s+1)) hn') F (V (j s+1) x))) -
       (∑ a ∈ range (k+1), coeff a (pair
        (panel_read hκ p.lower p.F (j s) (δ (j s)+x) (p.R (j s)) hn)
          F (V (j s) (δ (j s)+x))))| ≤ α s ^ M

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel
end
