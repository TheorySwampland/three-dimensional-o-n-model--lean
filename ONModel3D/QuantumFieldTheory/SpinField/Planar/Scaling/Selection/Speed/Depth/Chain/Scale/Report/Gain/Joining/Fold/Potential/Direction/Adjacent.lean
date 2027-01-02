module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Estimate.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Forward.Result

/-! Transport the actual measured insertion in one neighboring time step, including the derivative of the very same forward detector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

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
    {I : Type} [Fintype I] {p : Profile v g w Z D hκ r f S χ}
    {B : OrthonormalBasis I ℝ X}

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

open WordJet (testNorm)
open Actual.Ancestor.Insert (before after)
open Reverse (Test)

namespace Directions

variable (d : Directions p B)

variable [FiniteDimensional ℝ X]

set_option maxHeartbeats 2800000 in
theorem adjacent (hp : p.Certified)
    (hnative : ∀ n, Native g hκ p.lower (fun s => p.R s+1) p.Y p.F n)
    (hj : Tendsto j l g) (hj' : Tendsto (fun s => j s+1) l g)
    (ha : PositiveScale l α)
    (hr : window α =o[l] fun s => (p.R (j s):ℝ))
    (hr' : window α =o[l] fun s => (p.R (j s+1):ℝ))
    (k b P : ℕ) :
    ∀ᶠ s in l, ∀ n ≤ radius α b s, ∃ hn : n ≤ S (j s), ∃ hn' : n ≤ S (j s+1),
      ∀ {u v₀ : ℕ} (hu : u ≤ n) (hv : v₀ ≤ n), window α s ^ 2 ≤ u → window α s ^ 2 ≤ v₀ →
      ∀ x, ‖x‖ ≤ 1 → ∀ ξ, ‖ξ‖ ≤ 1 → ∀ f : Test A n, (∀ y, |f y| ≤ 1) →
        testNorm k 1 (after hκ p.lower p.F (d.columnAt ξ) (j s) x (p.R (j s)) hn hu f -
          Lag.pull B.toBasis ((measured_rows (Jet.row p.R p.F) (j s)).forward (D.pull v.K))
            (fun i z => Insert.pair (Advance.panel_read hκ p.lower p.F (j s+1) z
              (p.R (j s+1)) hn') f (Posterior.crop hv
                (Cell.value hκ p.lower (d.columnAt (B i)) (j s+1) z (p.R (j s+1)) v₀))) x ξ) ≤
            α s^P := by
  rcases l.eq_or_neBot with rfl | hl
  · exact eventually_bot
  obtain ⟨y,hy,hfast,hu,hv,hw⟩ := Adjacent.Estimate.scale
    (U := fun s => p.R (j s)) (V := fun s => p.R (j s+1)) ha hr hr'
  have hpush := Advance.Forward.result p.series p.state p.physical p.steps p.displayed hnative
    hj hy hu (p.supply hj hy hu)
  have ht := Adjacent.Estimate.arbitrary p d hp hj hj' hy hu hv hpush ha hfast hw k b P
  filter_upwards [ht,p.supply hj ha hr b,p.supply hj' ha hr' b] with s h h₁ h₂ n hn
  exact ⟨hn.trans h₁,hn.trans h₂,h n hn (le_min (hn.trans h₁) (hn.trans h₂))⟩

end Directions

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
