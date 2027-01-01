module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Refine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Husk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Annulus.ScaleBack
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Affine.Focus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Affine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Recurrence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Socket
import Mathlib.Tactic.Abel

/-! An unmarked word is evaluated without requiring its nominal units to form a legal layout. Marked words use the forest. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain

open Network Network.Flow
open Network.Flow.Mark (Book Space word token)
open Network.Flow.Mark.Book (sphere)
open QFTInfra.Foundation (Point radius)
open Insertion.Tree (Branch Template)
open Insertion.Tree.Route (packet hit)
open Finset
open scoped Classical
variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J]
    (F : Network.Flow.Frame κ) (b : Book κ) (L H : Space J →ₗ[J] J) (D : Module.End J (κ → J))
    (t : Sphere → Template (Space J) J κ)
    (y : Point 2) (g : Sphere)
local notation "E" => Space J
local notation "R₀" => Branch (Space J) Sphere

open Insertion.Tree.Route (sample physical)
open Insertion.Tree (evaluates forest)
open Network.Flow.Mark.Tree (nodes nodes_join)
open Network.Flow.Room
variable (D₁ : Matrix κ κ J) {w O v : Family} {F g} (hf : Fit F)

open Joint.Density
open Joint.Density.Annulus (total Total remote outer output far wrapped crown)
open Insertion.Tree.Route.Affine (Covariant)
open scoped Matrix
variable (K : Point 2 → Space J →ₗ[J] J)
    {N : Tuning κ} {n j : ℕ}
    {Z : Family → J} (hZ : b.Printed L D F Z) (he : F.ends = b.ends)
    (p₀ : Slot.Placement F (1/3)) (hK : Covariant K)
local notation "A" => Matrix.of (Book.entry D)
local notation "Q" => (F.ratio.val)

def field (F : Network.Flow.Frame κ) (v : Family) (z : Point 2) : J :=
  if Plain v then K z (word J v) else intensity b L D D₁ K F v z

theorem field_plain (h : Plain w) :
    field b L D D₁ K F w = fun z => K z (word J w) :=
  funext fun _ => ite_eq_left h

include hf in
theorem field_legal (h : Legal F.protect F.ratio.val w.2) :
    field b L D D₁ K F w = intensity b L D D₁ K F w := by
  funext z
  by_cases hh : Plain w
  · rw [field_plain b L D D₁ K hh]
    exact (root_plain b L (K z) D z D₁ hf hh h).symm
  exact ite_eq_right hh

include hf he p₀ hZ in
theorem field_exterior {y : Point 2} (hc : Enclosure F w g) (hp : Plain w)
    (hy : y ∈ remote F N (w,g) n) :
    field b L D D₁ K F w y =
      field b L D D₁ K F (Network.Flow.Frame.wrap ((w,g),n)) y +
        ∑ j ∈ range n, ∑ i,
          (A *ᵥ crown F Z (w,g) j) i * K y (b.front J (sphere F.ratio g j) i) := by
  rw [field_plain b L D D₁ K hp,Network.Flow.Frame.wrap,
    field_legal b L D D₁ hf K (hc.wrap n).legal]
  refine (exterior b L (K y) D y D₁ hf hZ he p₀ hc hp
    (miss_remote (t₀ := (w,g)) (F := F) (N := N) (n := n) hy)).trans ?_
  refine congrArg (fun z => intensity b L D D₁ K F (join w (ring g n)) y + z)
    (sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_)
  rw [mul_comm,Book.apply_entry]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain
end
