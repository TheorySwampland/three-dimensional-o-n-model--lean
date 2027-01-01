module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Pair
import Mathlib.Tactic.Ring

/-! At each registered position the decoded exterior is the raw reading of the entire output graph. All placements outside the carrier are assigned zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface

open Network Network.Flow Filter Finset MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Real (exp)
open scoped Classical Topology

variable {κ I Z : Type} {F : Frame κ} {M : Model F} {n : ℕ}
    {η a : Wide} {s t : ℝ}

variable {V : ℝ → Label I Z → Graph → ℝ} {k : Graph → ℝ}
    {R : ℝ → Table.Map (State I Z M n)}

open Acceleration.Support (Carrier Fiber)
open Acceleration.Start.Transfer (Values RootPair)
open Precision.Seed (Bare)

variable {κ' : Type} {G : Frame κ'} {u r c : ℝ} {X : Finset Site} {β γ : Wide}

abbrev Tile (G : Frame κ') (u r : ℝ) (X : Finset Site) := Site × Fiber G u r X

variable (φ : Tile G u r X → State I Z M n)
    (b ℓ : Tile G u r X → ℝ)
    (hφ : Measurable φ) (hb : Measurable b) {C : ℝ} (hC : 0 ≤ C)
    (h₁ : ∀ y, |b y| ≤ C)

def exterior (V : ℝ → Label I Z → Graph → ℝ) (s : ℝ) (i : Site) (v : Flow.Family) :=
  if h : Carrier G u r X v then
    let y : Tile G u r X := (i,⟨v,h⟩)
    ℓ y * V s (φ y).1 (φ y).2.val
  else 0

theorem exterior_at (V : ℝ → Label I Z → Graph → ℝ) (s : ℝ) (y : Tile G u r X) :
    exterior φ ℓ V s y.1 y.2.val = ℓ y * V s (φ y).1 (φ y).2.val := by
  rw [exterior,dite_eq_left y.2.property]

def output (R : ℝ → Table.Map (State I Z M n)) : ℝ → Table.Map (Tile G u r X) :=
  N.pull φ b hφ hb hC h₁ ∘ R

theorem Reads.output (h : Reads a R t k V)
    (hp : ∀ y : Tile G u r X, Slot.price G β.val y.2.val * b y * k (φ y).2.val =
      Acceleration.Start.Transfer.amount c y.2.val * ℓ y * charge a (φ y)) :
    ∀ᶠ s in 𝓝 t, ∀ y : Tile G u r X,
      Slot.price G β.val y.2.val * output φ b hφ hb hC h₁ R s y =
        Acceleration.Start.Transfer.amount c y.2.val * exterior φ ℓ V s y.1 y.2.val := by
  filter_upwards [h] with s hs y
  rw [exterior_at]
  apply mul_left_cancel₀ (charge_pos a (φ y)).ne'
  change charge a (φ y) * (Slot.price G β.val y.2.val * (b y * R s (φ y))) = _
  calc
    _ = (Slot.price G β.val y.2.val * b y) * (charge a (φ y) * R s (φ y)) := by ring
    _ = (Slot.price G β.val y.2.val * b y) *
        (k (φ y).2.val * V s (φ y).1 (φ y).2.val) :=
      congrArg ((Slot.price G β.val y.2.val * b y) * ·) (hs (φ y))
    _ = _ := by rw [← mul_assoc,hp]; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface
end
