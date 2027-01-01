module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Wall
import Mathlib.Tactic.Abel

/-! Below all spheres the open value stays fixed and the closed difference undergoes ordinary propagation. -/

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

omit [Algebra ℝ J] in
theorem peel (n k : ℕ) (x : R₀) :
    G (F.sink (n+1) g) x (k+1) = G (F.sink n g)
      ((t (F.sink (n+1) g)).wall.pass (hit y (F.sink (n+1) g)) (F.sink (n+1) g) x) k := by
  induction k with
  | zero =>
    have hh (s : Sphere) : sphere F.ratio s 0 = s :=
      Prod.ext rfl (Subtype.ext ((congrArg (s.2.val * ·) (pow_zero F.ratio.val)).trans (mul_one _)))
    simp only [packet,hh]
  | succ k ih =>
    rw [packet,Joint.Density.Wall.advance,ih]
    rfl

variable (he : ∀ s x, (t s).wall.erase x = b.erase L D s x)
    (n : ℕ) (hh : ∀ j < n, hit y (sphere F.ratio g j) = true)
    (x z : Branch (Space J) Sphere)

omit [Algebra ℝ J] in
include hh in
theorem kept : (G g x n).openPart = x.openPart := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [packet,hh n (Nat.lt_succ_self n),Insertion.Tree.Wall.open_inside]
    exact ih fun j hj => hh j (Nat.lt_succ_of_lt hj)

include hh he in
theorem difference (hz : z.openPart = x.openPart) :
    (G g z n).closed - (G g x n).closed = Z g (z.closed - x.closed) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ht (j : ℕ) (hj : j < n) := hh j (Nat.lt_succ_of_lt hj)
    rw [packet,packet,hh n (Nat.lt_succ_self n),
      Insertion.Tree.Wall.closed_inside,Insertion.Tree.Wall.closed_inside,
      kept F t y g n ht z,kept F t y g n ht x,hz,add_sub_add_right_eq_sub,
      ← map_sub,ih ht,Book.packet,he]

include he in
theorem left (hc : ∀ j < n, hit y (sphere F.ratio g j) = false) (v : E) :
    (G g (Branch.leaf v) n).openPart = Z g v n ∧
    (G g (Branch.leaf v) n).closed = 0 := by
  induction n with
  | zero => exact ⟨sub_zero _,rfl⟩
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := ih fun j hj => hc j (Nat.lt_succ_of_lt hj)
    unfold Branch.openPart at h₁
    simp only [packet,hc n (Nat.lt_succ_self n),Branch.openPart,Insertion.Tree.Wall.pass,
      Insertion.Tree.Wall.across,Insertion.Tree.Wall.first,Bool.false_eq_true,ite_false,
      add_zero,h₂,map_zero,← map_sub,h₁,Book.packet]
    exact ⟨he _ _,trivial⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain
end
