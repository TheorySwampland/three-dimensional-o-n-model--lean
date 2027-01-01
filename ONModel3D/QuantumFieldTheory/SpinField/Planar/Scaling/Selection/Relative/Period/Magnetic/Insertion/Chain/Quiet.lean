module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Slices
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Socket
import Mathlib.Tactic.Abel

/-! An insertion beyond the enclosing sphere acts on the entire marked word through its ordinary base state. -/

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
local notation "T" => physical b L H D D₁
local notation "R" => sample b L H D D₁ y F

open Insertion.Tree.Route (Quiet under rule base_eq base_packet)
open Insertion.Tree (states solves)
open Network.Flow.Mark.Tree (branch_induction mem_children mem_nodes)
open Joint.Density.Annulus (remote)

omit [Fintype κ] in
theorem miss_edge {N : Tuning κ} {n : ℕ} {y : Point 2} {g : Sphere} {w : Family}
    (hy : y ∈ remote F N (w,g) n) : hit y g = false := by
  rw [hit,decide_eq_false_iff_not]
  apply not_lt_of_ge
  exact le_trans (le_mul_of_one_le_right g.2.property.le (one_le_pow₀ F.period_gt.le))
    ((le_mul_of_one_le_right (mul_pos g.2.property (pow_pos F.period_pos N.hollow)).le
      (one_le_pow₀ F.ratio_ge)).trans hy.1)

omit [Algebra ℝ J] in
theorem exterior_packet (x : Branch (Space J) Sphere) (hx : x.Outside) (n : ℕ)
    (hg : ∀ i < n, hit y (sphere F.ratio g i) = false) :
    (packet t F.ratio y g x n).Outside := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [packet,hg n (Nat.lt_succ_self _)]
    exact (t _).wall.outside _ (ih fun i hi => hg i (Nat.lt_succ_of_lt hi))

include hf

theorem beyond (e : Enclosure F w g) (hy : hit y g = false) : (R w).Outside := by
  let f := rule T (token J) F.ratio y
  have hs : ∀ i ∈ nodes w, Quiet g (!hit y g) (states f F.protect F.ratio.val (nodes w) i) := by
    refine branch_induction hf.one F.ratio_ge fun i hi ih => ?_
    rw [solves f hf.one F.ratio_ge i hi]
    obtain ⟨a,rfl⟩ := mem_nodes.mp hi
    exact under T (token J) y (of_fit hf) (e.inside a) (Quiet.prod ih)
  have hz : Quiet g (!hit y g) (R w) :=
    Quiet.prod (fun i hi => hs i (mem_children.mp hi).1)
  exact hz.2.2 (by rw [hy]; rfl)

variable (K : Point 2 → Space J →ₗ[J] J) {N : Tuning κ} {n : ℕ}

theorem outside_state (e : Enclosure F w g) (hy : y ∈ remote F N (w,g) n) :
    field b L D D₁ K F w y = K y (b.state L D F w) := by
  have hh := beyond b L (K y) D y D₁ hf e (miss_edge (F := F) (w := w) (N := N) (n := n) hy)
  rw [field_legal b L D D₁ hf K e.proper.legal,intensity,root,Insertion.Tree.Reading.root,
    Branch.openPart,hh.1,hh.2,map_zero,sub_zero,add_zero,
    base_eq b L (K y) D D₁ y hf e.proper.legal]
  rfl

theorem packet_state (e : Enclosure F w g) (hy : y ∈ remote F N (w,g) n) :
    field b L D D₁ K F (Network.Flow.Frame.wrap ((w,g),n)) y =
      K y (b.packet L D F.ratio g (b.state L D F w) n) := by
  have hh := beyond b L (K y) D y D₁ hf e (miss_edge (F := F) (w := w) (N := N) (n := n) hy)
  have hz := exterior_packet (F := F) (g := g) (physical b L (K y) D D₁) y _ hh n
    (miss_remote (F := F) (N := N) (t₀ := (w,g)) (n := n) hy)
  rw [Network.Flow.Frame.wrap,field_legal b L D D₁ hf K (e.wrap n).legal,
    intensity,root,wrap b L (K y) D y D₁ hf e,Insertion.Tree.Reading.root,
    Branch.openPart,hz.1,hz.2,map_zero,sub_zero,add_zero,
    base_packet,base_eq b L (K y) D D₁ y hf e.proper.legal]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain
end
