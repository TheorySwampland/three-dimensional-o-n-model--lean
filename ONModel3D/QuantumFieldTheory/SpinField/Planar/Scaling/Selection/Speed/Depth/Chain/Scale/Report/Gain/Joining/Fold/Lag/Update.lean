module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Average

/-! Use the native one-cell estimate on each translated fine insertion with a common measured parent test. The full parent volume and its own normalization are retained. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag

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


theorem averaged_step (d : Directions p B)
    (hnative : ∀ n, Native g hκ p.lower (fun s => p.R s+1) p.Y p.F n)
    (hj : Tendsto j l g) (ha : PositiveScale l α)
    (hr : window α =o[l] fun s => (p.R (j s):ℝ)) (k b P : ℕ) :
    ∀ᶠ s in l, ∀ n ≤ radius α b s, ∃ hn : combine n m ≤ S (j s),
      ∀ {u v₀ : ℕ} (hu : u ≤ n) (hv : v₀ ≤ n), window α s ^ 2 ≤ u → window α s ^ 2 ≤ v₀ →
      ∀ x, ‖x‖ ≤ 1 → ∀ ξ, ‖ξ‖ ≤ 1 → ∀ f : Test A n, (∀ y, |f y| ≤ 1) →
      ∀ h ≤ k, ∀ W : Direction, ∀ ρ : ℝ,
        |(∑ c : ↥(box m), coeff h (C (((width m:ℝ)*ρ)^3) *
          (W * inCell hκ p.lower v.interior p.F (d.columnAt ξ) (j s) x (p.R (j s)) hn hu f c))) -
          Fintype.card (↥(box m)) * coeff h (C (ρ^3) * (W *
            after hκ p.lower p.F (d.columnAt ξ) (j s) x (p.R (j s))
              ((le_combine n m).trans hn) hv f))| ≤
          Fintype.card (↥(box m)) * (|ρ^3| * testNorm k 1 W * α s^P) := by
  filter_upwards [d.step hnative hj ha hr k b P] with s hs n hn
  obtain ⟨hn,hstep⟩ := hs n hn
  refine ⟨hn,fun {u v₀} hu hv hu' hv' x hx ξ hξ f hf h hh W ρ => ?_⟩
  have he := hstep hu hv hu' hv' x hx ξ hξ f hf
  rw [← inCell_sum] at he
  exact cell_average he hh W ρ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag
end
