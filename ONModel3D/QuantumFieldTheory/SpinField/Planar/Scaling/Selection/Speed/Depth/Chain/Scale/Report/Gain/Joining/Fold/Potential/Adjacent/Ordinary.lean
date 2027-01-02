module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Align
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Iterate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Uniform

/-! Compare both original fields in the shift quotient before differentiating in a detector direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent

open Filter Finset MeasureTheory NonGaussian Reference Asymptotics
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Critical
open Meet (window PositiveScale depth)
open Meet.Reading (positive Hilbert)
open Chain.Scale.Report.Gain.Carrier.Balance (display)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Selection.Letter.Packet.Field (Model)
open Actual.Jet (Fields Laws)
open Actual.Residual (slice slot after)
open Actual.Overlap (Setting)
open Actual.Overlap.Neighbor (Position)
open Real (exp)
open scoped Classical Topology

local notation "Time" => ℕ × ℤ

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
    {g l : Filter ℕ} {w y : ℕ → ℝ} {Z : ℕ → Letters A} {D : Detector A X}
    {κ : ℝ} {hκ : 0 < κ} {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Update.Layers A}
    {S j : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}
    (p : Profile v g w Z D hκ r f S χ)

open Actual.Overlap (Trial)
open Actual.Overlap.Neighbor (index panel reset turn)
open Actual.Overlap

variable {n k : ℕ} {x : ℕ → X}
local notation "q₁" => index Z j
local notation "q₂" => index Z (Neighbor.next j)
local notation "S₀" => panel S j
local notation "π₁" => (fun s => min_le_left (S (j s)) (S (Neighbor.next j s)))
local notation "π₂" => (fun s => min_le_right (S (j s)) (S (Neighbor.next j s)))
local notation "σ₀" => scan p j x y n
local notation "H₁" => Placement.field hκ p.lower p.Y p.R j y (turn y x) n ∘ after
local notation "H₂" => Placement.field hκ p.lower p.Y p.R (Neighbor.next j) y (reset y σ₀) n
local notation "G₁" => Overlap.crop (S := S ∘ j) (S' := S₀) π₁
  (fun i => Placement.row p.F p.R j y (turn y x) n (after i))
local notation "G₂" => Overlap.crop (S := S ∘ Neighbor.next j) (S' := S₀) π₂
  (Placement.row p.F p.R (Neighbor.next j) y (reset y σ₀) n)

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 4096 in
theorem ordinary [FiniteDimensional ℝ X] [l.NeBot] [CompleteSpace X] (hj : Tendsto j l g) (hj' : Tendsto (Neighbor.next j) l g) (hy : PositiveScale l y)
    (hr : window y =o[l] fun s => (p.R (j s):ℝ))
    (hr' : window y =o[l] fun s => (p.R (Neighbor.next j s):ℝ))
    (hpush : Overlap.Pushed l y j v.interior p.R p.F)
    (hx : ∀ᶠ s in l, ‖x s‖ ≤ 1) (hk : 4 ≤ k) (hn : k+4 ≤ n) :
    ∃ i, Stream.Match l y (q := q₂) (fun _ => p.hh _) S₀ H₁ H₂ G₁ G₂ k i := by
  have hS := Neighbor.setting p.geometry p.hh
    (p.compare (Chain.Scale.Report.Gain.Carrier.Balance.Phase.schedule 0)) hj hj' hy hr hr'
  have hr₀ := Neighbor.route (Actual.Bridge.lower p.geometry (le_max_left ..))
    p.hz p.hh hj hj' hy hr hr'
  obtain ⟨_,_,u,v,he⟩ := align p hj hj' hy hr hr' hpush hx (by omega : 0 < n) hS
  exact iterate p.W hr₀ (p.axis.lower _ p.axis.fixed) p.away p.positive
    (hs₀ := Neighbor.floor p.geometry.floor j) hS (Overlap.uniform p.state p.admits)
    u v he hk hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent
end
