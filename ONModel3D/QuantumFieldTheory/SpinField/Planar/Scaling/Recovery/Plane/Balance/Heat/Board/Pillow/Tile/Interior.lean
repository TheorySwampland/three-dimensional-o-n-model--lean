module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Tile.Exposed

/-! The four-hole network in common reflected coordinates. The
variable height of a band, the height of its gap and its horizontal
width occur in separate rectangle factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow.Tile

open Pressure.Thermal.Pillow (alternate four)
open Space Optimize
open scoped Classical

set_option synthInstance.maxSize 1024

variable {n m : ℕ} {d a b c : ℕ+}

def marks (L g : ℕ) (u v : G (Active d L n)) : Marks n (2*L+2*g) d :=
  fun s r t i => Time.loop L g
    (fun j => (pick u.1 s r t j i,pick v.1 s r t j i))
    (fun j => (pick u.2 s r t j i,pick v.2 s r t j i))


theorem relabelled {X I : Type} [Fintype X] [e : DecidableEq X] (D : Double X)
    (L g : ℕ) [NeZero (2*L+2*g)] (E : I ≃ (Fin L → D.Ports n 1)) (u v : I × I) :
    (Time.active (D.layer n) L g).submatrix (E.prodCongr E) (E.prodCongr E) u v =
      ∑ x, D.columns n (2*L+2*g) (Time.loop L g
        (fun j => (E u.1 j,E v.1 j)) (fun j => (E u.2 j,E v.2 j))) x := by
  rw [show e = Classical.typeDecidableEq X from Subsingleton.elim _ _]
  exact D.active_columns n L g (E u.1) (E u.2) (E v.1) (E v.2)

variable [NeZero m]

def interior (p : Marks n m d) (U : Grid n m d b) : ℝ :=
  ∏ r, ∏ t, cylinder (U r t) *
    ∏ s, cover (p s r t) (horizontal (U r t) (!s))

def belt (B : Bool → Rect n m d c) (C : Bool → Rect n m a c) : ℝ :=
  (∏ t, body (B t)) * (∏ z, body (C z)) *
    ∏ t, ∏ z, Space.join (vertical (B t) (!z)) (vertical (C z) t)

def opening (p : Bool → Bool → Label n m d) (B : Bool → Rect n m d c) : ℝ :=
  ∏ t, ∏ r, cover (p r t) (horizontal (B t) r)

def exterior (p : Marks n m d) (U : Outer n m d a b c) : ℝ :=
  (∏ r, ∏ z, cylinder (U.1 r z)) *
  (∏ s, belt (U.2.1 s) (U.2.2 s) * opening (p s) (U.2.1 s)) *
  (∏ r, ∏ s, ∏ z, Space.join (horizontal (U.1 r z) (!s)) (horizontal (U.2.2 s z) r))

variable (d a b c)
local notation "W" => alternate d a
local notation "H" => alternate b c

theorem product_inner (p : Fin m → (surface W H four).Signs n 1) (v : Pieces W H four n m) :
    (∏ i, weight W H four p v i) =
      interior (innerMark d a b c p) (arrangeInner d a b c n m v) := by
  rw [← inner.prod_comp,Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun r _ => Finset.prod_congr rfl fun t _ =>
    congrArg₂ (· * ·) (hole_cylinder d a b c v r t) (hole_faces d a b c p v r t)

theorem sum_inner (p : Fin m → (surface W H four).Signs n 1) :
    (∑ u, (surface W H four).columns n m p u) =
      ∑ U : Grid n m d b, interior (innerMark d a b c p) U := by
  let e := (pieces W H four).trans (arrangeInner d a b c n m)
  rw [← e.sum_comp]
  exact Finset.sum_congr rfl fun u _ =>
    (columns_eq W H four p u).trans (product_inner d a b c p _)

omit [NeZero m] in
theorem inner_entry (L g : ℕ) [NeZero (2*L+2*g)] (u v : G (Active d L n)) :
    let e := innerLabels d a b c L n
    let D := surface W H four
    (Time.active (D.layer n) L g).submatrix (e.prodCongr e) (e.prodCongr e) u v =
      ∑ U : Grid n (2*L+2*g) d b, interior (marks L g u v) U := by
  intro e D
  rw [relabelled D L g e u v,sum_inner]
  have he : innerMark d a b c
      (Time.loop L g (fun j => (e u.1 j,e v.1 j)) (fun j => (e u.2 j,e v.2 j))) =
      marks L g u v := by
    funext s r t i k
    exact inside_mark d a b c L g n u.1 u.2 v.1 v.2 s r t i k
  rw [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow.Tile
end
