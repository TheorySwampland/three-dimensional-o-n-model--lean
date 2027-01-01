module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Erase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Orientation

/-! Construct the insertion state by multiplying at magnetic legs and passing the concentric walls in order from the inside out. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route

open Finset
open scoped Classical
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Network.Flow (Sphere Item Family Within)
open Network.Flow.Mark (Leg)
open Network.Flow.Mark.Book (sphere)
open Network.Flow.Room (Ratio Inside Outside Encloses)

variable {E J κ : Type} [CommRing E] [CommRing J] [Module J E] [Fintype κ]
    {A : ℝ} {B : Spacing} {q g : Sphere} {k : Bool} {i : Item}
    {n m : ℕ} {O : Family} {a : Fin O.1}
    (t : Sphere → Template E J κ) (ℓ : Leg → E) (y : Point 2)

def hit (y : Point 2) (g : Sphere) : Bool := decide (radius (y-g.1) < g.2.val)

def packet (t : Sphere → Template E J κ) (B : Spacing) (y : Point 2)
    (q : Sphere) (x : (Branch E Sphere)) : ℕ → (Branch E Sphere)
  | 0 => x
  | n+1 => (t (sphere B q n)).wall.pass (hit y (sphere B q n)) (sphere B q n)
      (packet t B y q x n)

def rule (t : Sphere → Template E J κ) (ℓ : Leg → E) (B : Spacing) (y : Point 2) :
    Item → (Branch E Sphere) → (Branch E Sphere)
  | .inl x, z => Branch.leaf (ℓ x) * z
  | .inr (c,d,n), z => packet t B y (c,d) z (n+1)

theorem sphere_add (B : Spacing) (q : Sphere) (n m : ℕ) :
    sphere B (sphere B q n) m = sphere B q (n+m) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change q.2.val * B.val^n * B.val^m = q.2.val * B.val^(n+m)
  rw [mul_assoc,pow_add]

theorem packet_add (B : Spacing) (q : Sphere) (x : (Branch E Sphere)) (n m : ℕ) :
    packet t B y q x (n+m) = packet t B y (sphere B q n) (packet t B y q x n) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [← Nat.add_assoc,packet,packet,ih,sphere_add]

theorem packet_path (hn : ∀ j < n, g ≠ sphere B q j) (k : Bool) :
    Path J g k (fun x => packet t B y q x n) := by
  induction n with
  | zero => exact Path.identity
  | succ n ih =>
    exact (Path.wall (t (sphere B q n)) (hit y (sphere B q n))
      (hn n (Nat.lt_succ_self n))).comp (ih fun j hj => hn j (Nat.lt_succ_of_lt hj))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route
end
