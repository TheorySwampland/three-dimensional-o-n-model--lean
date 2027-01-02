module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Decay.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Erase
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Read a multiset in physical lattice units relative to the shell center. Repeated labels keep their multiplicity and their individual normalization factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Input

open Critical Network Network.Flow Finset MeasureTheory PowerSeries
open WordJet (Direction testNorm)
open Flow.Mark (Space Book Leg token)
open Lag.Puncture.Tile (address)
open QFTInfra.Foundation (Point)
open Lag.Endcap
open scoped Classical Topology

variable {κ A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : Frame κ) (N : Tuning κ)
    (mark : Fin 2 → A → ℝ) (U : ℤ → Reference.Expansion ℕ A X)
    (V : ℕ → ∀ j : ℕ, X → X → (↥(box (j^2)) → A) → Direction)
    (s j : ℕ) (x y : X) (g : Sphere) (w : Multiset Leg)


def location (a : Spacing) (p : Point 2) (l : Leg) : Site :=
  Collision.cell a (l.1-p)

def support (a : Spacing) (p : Point 2) (w : Multiset Leg) : Finset Site :=
  (w.map (location a p)).toFinset

def letters (mark : Fin 2 → A → ℝ) (a : Spacing) (p : Point 2)
    (w : Multiset Leg) (S : Finset Site) (z : ↥S → A) :=
  (w.map fun l => if h : location a p l ∈ S then mark l.2.2 (z ⟨_,h⟩) else 0).prod

def product (c : Site) : Direction :=
  let a := Signal.step F j
  let S := support a g.1 w
  Density.hole U s j (V s j) x y c (letters mark a g.1 w S) *
    (w.map fun l => Relay.Positive.divisor mark U s (-(j:ℤ)) x ⌊l.2.1.val/a.val⌋₊).prod

def region (F : Frame κ) (N : Tuning κ) (g : Sphere) : Set (Point 2) :=
  {z | (((0,g.2),0),z) ∈ F.beyond N id 0}

theorem region_eq (n : ℕ) :
    region F N (Book.sphere F.ratio g (n+1)) = Decay.shell F N g.2 n := by
  ext z
  simp only [region,Decay.shell,Frame.beyond,Set.mem_ofPred_eq,Book.sphere,id_eq,
    Nat.zero_add,pow_zero,mul_one]
  ring_nf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Input
end
