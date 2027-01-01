module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Pass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Physical
import Mathlib.Tactic.Abel

/-! A closed contribution at the deepest wall propagates by the ordinary packet through the remaining walls. -/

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
local notation "G" => packet t F.ratio y
local notation "Z" => b.packet L D F.ratio

open Insertion.Tree.Route (physical erase_eq)
open Joint.Density.Wall (sequence sequence_apply observe advance)

variable (D₁ : Matrix κ κ J) (x : Space J) {n : ℕ}
local notation "T" => physical b L H D D₁
local notation "X" => (Branch.leaf x : Branch E Sphere)

theorem inside (g : Sphere) : ((T) g).wall.inside x =
    -(∑ i, observe b H D g x i • b.front J g i) := by
  simp only [observe,Book.apply_entry]
  rfl

omit [Fintype κ] in
theorem first_hit (hh : ∀ j < n+1, hit y (sphere F.ratio (F.sink (n+1) g) j) = true) :
    hit y (F.sink (n+1) g) = true := by
  have he : ∀ s : Sphere, sphere F.ratio s 0 = s := fun s =>
    Prod.ext rfl (Subtype.ext ((congrArg (s.2.val * ·) (pow_zero F.ratio.val)).trans (mul_one _)))
  simpa only [he] using hh 0 (Nat.zero_lt_succ n)

omit [Fintype κ] in
theorem rest_hit (hh : ∀ j < n+1, hit y (sphere F.ratio (F.sink (n+1) g) j) = true) :
    ∀ j < n, hit y (sphere F.ratio (F.sink n g) j) = true := by
  intro j hj
  rw [← advance F]
  exact hh (j+1) (Nat.succ_lt_succ hj)

theorem closed_sub (hh : ∀ j < n+1, hit y (sphere F.ratio (F.sink (n+1) g) j) = true) :
    (packet T F.ratio y (F.sink (n+1) g) X (n+1)).closed -
      (packet T F.ratio y (F.sink n g) X n).closed =
    -(∑ i, observe b H D (F.sink (n+1) g) x i •
      Z (F.sink n g) (b.front J (F.sink (n+1) g) i) n) := by
  rw [peel F T y g n n,first_hit F y g hh,
    difference F b L D T y _ (erase_eq b L H D D₁) n (rest_hit F y g hh) X _
      (Insertion.Tree.Wall.open_inside ..),Insertion.Tree.Wall.closed_inside]
  have he : (X).openPart = x := sub_zero _
  rw [show (X).closed = 0 from rfl,map_zero,zero_add,sub_zero,he,inside,
    ← sequence_apply b L D F _ n]
  simp only [map_neg,map_sum,map_smul,sequence_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain
end
