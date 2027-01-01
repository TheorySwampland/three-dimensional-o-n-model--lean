module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Quiet

/-! A distinct wall cannot introduce the distinguished seam. If it also misses the insertion point it preserves an exterior state. -/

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

theorem pass_quiet {x : (Branch E Sphere)} (w : Wall E) (hx : Quiet g k x) (h : g ≠ q)
    (hm : k = true → q.2.val ≤ radius (y-q.1)) :
    Quiet g k (w.pass (hit y q) q x) := by
  obtain ⟨h₁,h₂⟩ := w.prior (hit y q) h x
  refine ⟨?_,?_,fun hk => ?_⟩
  · rw [h₁,hx.1]
    simp [Wall.across]
  · rw [h₂,hx.1,hx.2.1]
    simp [Wall.carry]
  have he : hit y q = false := by
    simp [hit,not_lt.mpr (hm hk)]
  rw [he]
  exact w.outside _ (hx.2.2 hk)

theorem packet_quiet {x : (Branch E Sphere)} (hx : Quiet g k x)
    (hn : ∀ j < n, g ≠ sphere B q j ∧
      (k = true → (sphere B q j).2.val ≤ radius (y-(sphere B q j).1))) :
    Quiet g k (packet t B y q x n) := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    have hm := hn n (Nat.lt_succ_self _)
    exact pass_quiet y _ (ih fun j hj => hn j (Nat.lt_succ_of_lt hj)) hm.1 hm.2

theorem leaf_quiet (e : E) : Quiet g k (Branch.leaf e) :=
  ⟨rfl,rfl,fun _ => Branch.leaf_outside e⟩

theorem rule_quiet {x : (Branch E Sphere)} (hx : Quiet g k x)
    (hn : ∀ j < i.marks, g ≠ i.sphere B j ∧
      (k = true → (i.sphere B j).2.val ≤ radius (y-(i.sphere B j).1))) :
    Quiet g k (rule t ℓ B y i x) := by
  rcases i with i|⟨z,r,n⟩
  · exact (leaf_quiet _).mul hx
  exact packet_quiet (B := B) (q := (z,r)) (n := n+1) t y hx hn

theorem rule_path [IsScalarTower J E E] (hn : ∀ j < i.marks, g ≠ i.sphere B j) (k : Bool) :
    Path J g k (rule t ℓ B y i) := by
  rcases i with i|⟨z,r,n⟩
  · exact Path.left (fun _ => Branch.leaf_outside (ℓ i)) rfl rfl
  exact packet_path (B := B) (q := (z,r)) (n := n+1) t y hn k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route
end
