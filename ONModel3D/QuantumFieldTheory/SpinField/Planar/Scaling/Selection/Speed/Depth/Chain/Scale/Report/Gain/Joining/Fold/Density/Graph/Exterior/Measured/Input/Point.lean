module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Input.Functional
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Ambient
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Point labels in the translated shell are read on the same ambient table. Their repeated occurrences retain distinct normalization factors, even at coincident lattice locations. -/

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

open Meet.Reading (project)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)

variable {S T : Finset Site} {c : Site}


def spin (S : Finset Site) (l : Leg) (z : ↥S → A) : Direction :=
  let a := Limb.lattice (Signal.step F j) g.1 l
  if h : a.1 ∈ S then Lag.Puncture.original mark U s j x a (z ⟨_,h⟩) else 0

def factors : Direction :=
  (w.map fun l => Relay.Positive.divisor mark U s (-(j:ℤ)) x
    ⌊l.2.1.val/(Signal.step F j).val⌋₊).prod

local notation "a₀" => Signal.step F j
local notation "H" => spin F mark U s j x g S

theorem point_apply (l : Leg) (h : location a₀ g.1 l ∈ S) (z : ↥S → A) :
    H l z = C (mark l.2.2 (z ⟨_,h⟩)) *
      Relay.Positive.divisor mark U s (-(j:ℤ)) x ⌊l.2.1.val/(a₀).val⌋₊ := by
  have hl : (Limb.lattice a₀ g.1 l).1 ∈ S := h
  simp only [spin,dite_eq_left hl]
  rfl

theorem supported_cons (l : Leg) (w : Multiset Leg) (a : Spacing) (p : Point 2) :
    support a p (l ::ₘ w) = insert (location a p l) (support a p w) := by
  simp [support]

theorem point_product (hT : T ⊆ S) (hw : support a₀ g.1 w ⊆ T) (z : ↥S → A) :
    Limb.place H (w.map (token Direction)).prod z =
      C (letters mark a₀ g.1 w T (project hT z)) * factors F mark U s j x w := by
  induction w using Multiset.induction_on with
  | empty => simp [letters,factors]
  | cons l w ih =>
    rw [supported_cons,insert_subset_iff] at hw
    rw [Multiset.map_cons,Multiset.prod_cons,map_mul,Limb.place_token,Pi.mul_apply,
      ih hw.2,point_apply F mark U s j x g l (hT hw.1)]
    simp only [letters,factors,Multiset.map_cons,Multiset.prod_cons,dite_eq_left hw.1,map_mul]
    have ht : project hT z ⟨location a₀ g.1 l,hw.1⟩ = z ⟨_,hT hw.1⟩ := rfl
    rw [ht]
    exact mul_mul_mul_comm ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Input
end
