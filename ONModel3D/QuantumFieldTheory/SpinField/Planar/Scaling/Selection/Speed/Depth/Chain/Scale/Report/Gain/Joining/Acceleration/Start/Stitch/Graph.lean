module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Index
import Mathlib.Tactic.Linarith

/-! A mark is numbered by its original item and its level. Its side test takes place in the chart in which that mark was printed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch

open Finset Network Network.Flow Network.Flow.Mark
open Letter.Period.Magnetic.Insertion.Tree (Branch Wall Template)
open Spherical Spherical.Mixed
open Spherical.Mixed.Magnetic (Carries Compatible allowed)
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

variable {κ J ι : Type} [CommRing J] {z w u : Atlas.Space}
    {x y : Branch (Space J) ι} {a : J} {h t : Space J}
    {L H P : Space J →ₗ[J] J}

open Letter.Period.Magnetic.Insertion.Tree.Route (hit)
open Network.Flow.Room (markSet)
variable [Fintype κ] [Algebra ℝ J] (b : Book κ) (D : Module.End J (κ → J))
    (C : Matrix κ κ J) (L H : Space J →ₗ[J] J) (F : Frame κ)
    (g : Graph) (z : Atlas.Space) (Y : Atlas.Space)

local notation "P₀" => kinds g.word
local notation "σ" => form (P₀)
local notation "I" => Diagram.Chain (σ)

def seat (i : I) := pick (chained (P₀)) i

def number (i : I) (j : ℕ) := Nat.pair (seat g i).val j

theorem number_mem (i : I) (j : ℕ) (hj : j ≤ (σ).2.2 i) : number g i j ∈ markSet g.word := by
  rw [number,Room.mem_markSet,Room.pair_mark]
  have h : (g.word.2 (seat g i)).marks ≠ 0 := pick_chained (P₀) i
  change j ≤ (g.word.2 (seat g i)).marks - 1 at hj
  omega

def chartOf (i : I) := g.pole (seat g i)

def side (i : I) (j : ℕ) :=
  if Y = -chartOf g i then false else
    hit (Atlas.coord (chartOf g i) Y) (Book.sphere F.ratio ((draw (P₀) g.word.2).2 i) j)

def output : Branch (Space J) ℕ :=
  program b D C L H F (draw (P₀) g.word.2) (draw (P₀) (g.place z).2)
    (chartOf g) z (side F g Y) (number g)

theorem output_complete : (output b D C L H F g z Y).Complete (markSet g.word) :=
  program_complete (number_mem g)

def fixedState (p : Fin g.word.1 → ℕ) :=
  Source.value L (token J ∘ labels b F.ratio (draw p g.word.2) (draw p (g.place z).2)
    (fun i => g.pole (pick (chained p) i)) z) (Book.key D)
    ((b.scheme (form p)).program F.protect F.ratio.val (draw p (g.place z).2))

theorem output_base : (output b D C L H F g z Y).base = g.state z b L D F := by
  rw [output,program_base]
  change fixedState b D L F g z (kinds g.word) = fixedState b D L F g z (kinds (g.place z))
  rw [g.same_kinds]

theorem decompose :
    (Template.read L H).total (output b D C L H F g z Y) =
      (Template.read L H).root (output b D C L H F g z Y) +
      ∑ m ∈ markSet g.word, (Template.read L H).edge (output b D C L H F g z Y) m :=
  (Template.read L H).decomposition _ (output_complete ..)

variable {L H C z g} {C' : Matrix κ κ J} {d : ℝ}

theorem output_match (hr : Agreement z w a L H P C C') (hf : Fit F)
    (hp : g.Protected d F.ratio.val) (hd : 16*(F.protect*F.period) ≤ d)
    (hi : g.Internal d F.ratio.val) (hz : ‖z‖ = 1) (ht : g.Clearance (d/2) F.ratio.val z)
    (hw : ‖w‖ = 1) (hc : g.Clearance (d/2) F.ratio.val w) :
    Matched z w a (output b D C L H F g z Y) (output b D C' L P F g w Y) := by
  have hl := (Graph.span hf hd).1
  have hh : 32 ≤ d := by linarith only [hl,Book.bound hf]
  exact program_match b D F (side F g Y) (number g) hz hr (fun i => g.unit (seat g i))
    (Graph.placed_leg hz ht hc hi hh F.ratio_ge) (Graph.placed_wall ht hi hh F.ratio_ge)
    (Graph.placed_wall hc hi hh F.ratio_ge) (hp.schedule hc ht hl hf.one F.ratio_ge hw hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch
end
