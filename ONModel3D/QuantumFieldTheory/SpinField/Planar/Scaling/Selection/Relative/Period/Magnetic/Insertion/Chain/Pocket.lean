module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Section
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Socket
import Mathlib.Tactic.Abel

/-! Each inner layer used in the contact recurrence fits as one legal piece. -/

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

variable {N : Tuning κ} (hn : Margins F N) (hp : Slot.Placement F (1/3))
    (hg : ∃ p : ℤ, g.2.val = F.period^p)
include hf

omit [Fintype κ] in
theorem ring_piece (n : ℕ) (hv : Enclosure F v (bottom F.ratio g n)) :
    Piece F g (join (ring (bottom F.ratio g n) n) v) := by
  have ht := proper_ring hv.power n
  have hl := line_in F.ratio_ge g n
  refine ⟨⟨Legal.join ht.legal hv.proper.legal
    (fun i j => (ring_inside (hv.inside j) n i).symm),
    Slot.tuned_join F ht.tuned hv.proper.tuned⟩,?_⟩
  intro i
  cases i using Fin.addCases with
  | left i =>
    simp only [join,Fin.append_left]
    exact ring_local (of_fit hf) hl i
  | right i =>
    simp only [join,Fin.append_right]
    exact lt_of_lt_of_le ((hv.inside i).localAt (of_fit hf)) hl.le

include hg

omit [Fintype κ] in
include hn in
theorem husk_piece (c : Fin 2) (n : ℕ) :
    Piece F g (join (ring (bottom F.ratio g n) n) (leafAt F N (bottom F.ratio g n) c)) :=
  ring_piece hf n ⟨leaf_proper N (power_bottom hg n) c,power_bottom hg n,hn.leaf_inside hf _ c⟩

omit [Fintype κ] in
include hp in
theorem stem_piece (i : Fin F.ends.count) (n : ℕ) :
    Piece F g (arm F.ratio F.ends.unit (F.ends.inner i) g n) := by
  have hu : resize F.ratio (bottom F.ratio g (n+1)) = bottom F.ratio g n := by
    refine Prod.ext rfl (Subtype.ext ?_)
    change F.ratio.val * (bottom F.ratio g (n+1)).2.val = _
    rw [bottom_step,mul_div_cancel₀ _ F.ratio.property.ne']
  have he := core_enclosure hf hp (power_bottom hg (n+1)) i
  rw [hu] at he
  rw [arm_eq]
  exact ring_piece hf n he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain
end
