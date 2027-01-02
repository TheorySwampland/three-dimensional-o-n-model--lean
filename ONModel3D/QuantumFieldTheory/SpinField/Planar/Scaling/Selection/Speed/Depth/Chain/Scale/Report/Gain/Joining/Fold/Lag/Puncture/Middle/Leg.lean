module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Reading

/-! A single exterior leg depends only on its own mark and the chosen table. A distant site keeps its original ring. A near site reads the original magnetic point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle

open Critical Filter Finset Network Reference TreeJet WordJet
open Network.Flow.Mark (Book)
open Survey (Index shell thickness)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Actual.Ancestor (BoundedJet)
open Relay.Truncate (baseline)
open Real (exp)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m g s j k : ℕ} {S : Finset Site} {c : Site}
    {U : ℤ → Reference.Expansion ℕ A X} {K : Channel (width m) A}
    {p : List Signal.Mark} {mark : Fin 2 → A → ℝ}
local notation "Y₀" => shell m g (thickness 4 j)

def leg (K : Channel (width m) A) (g : ℕ) (mark : Fin 2 → A → ℝ)
    (hb : Baseline U s (-(j:ℤ))) (S : Finset Site) (x : X) (c : Site) (a : Signal.Mark) :
    (↥S → A) → Direction :=
  let Y := shell m g (thickness 4 j) a
  if h : a.1 ∈ S ∧ Entry.support K Y ⊆ S then
    let M := fun z : ↥S → A => original mark U s j x a (z ⟨a.1,h.1⟩)
    let T := Entry.sample K Y h.2
    if distant g c a then report T (Condition.forecast (TreeJet.table hb S x) T M) else M
  else 0

theorem leg_at (K : Channel (width m) A) (g : ℕ) (mark : Fin 2 → A → ℝ)
    (hb : Baseline U s (-(j:ℤ))) (S : Finset Site) (x : X) (c : Site) (a : Signal.Mark)
    (ha : a.1 ∈ S) (hY : Entry.support K (shell m g (thickness 4 j) a) ⊆ S) :
    let M := fun z : ↥S → A => original mark U s j x a (z ⟨a.1,ha⟩)
    let T := Entry.sample K (shell m g (thickness 4 j) a) hY
    leg K g mark hb S x c a =
      if distant g c a then report T (Condition.forecast (TreeJet.table hb S x) T M) else M := by
  simp only [leg,dite_eq_left (And.intro ha hY)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle
end
