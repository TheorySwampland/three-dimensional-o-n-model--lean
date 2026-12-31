module

public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Geometry.Adj
import Mathlib.Tactic

/-! A walk whose edges have both endpoints in a prescribed region.
At the end, erasing loops gives a simple route with all its origins
in the same finite box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Geometry

open Relation Finset
open Sign (Route)

def Path (S : Site → Prop) : Site → Site → Prop :=
  ReflTransGen (fun u v => Adj u v ∧ S u ∧ S v)

namespace Path

variable {S T : Site → Prop} {u v w : Site}

theorem nil (u : Site) : Path S u u := ReflTransGen.refl

theorem edge (e : Adj u v) (hu : S u) (hv : S v) : Path S u v :=
  ReflTransGen.single ⟨e,hu,hv⟩

theorem trans (h : Path S u v) (g : Path S v w) : Path S u w :=
  ReflTransGen.trans h g

theorem symm (h : Path S u v) : Path S v u := by
  induction h with
  | refl => exact nil _
  | tail _ e ih => exact (edge e.1.symm e.2.2 e.2.1).trans ih

theorem shift (h : Path S u v) (z : Site) (hs : ∀ y, S y → T (z+y)) :
    Path T (z+u) (z+v) := by
  induction h with
  | refl => exact nil _
  | tail _ e ih => exact ih.trans (edge (e.1.add z) (hs _ e.2.1) (hs _ e.2.2))

theorem route {a : ℝ} {x : Site → ℝ} {D : Finset Site} (h : Path S u v)
    (hs : ∀ y, S y → y ∈ D ∧ a ≤ x y) :
    ∃ U ⊆ D, Route (fun y z => Adj y z ∧ a ≤ x y ∧ a ≤ x z) u v U := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨∅,empty_subset _,.here _⟩
  | @head y z e _ ih =>
    obtain ⟨U,hU,hp⟩ := ih
    have hy := hs y e.2.1
    obtain ⟨V,hV,hV'⟩ := hp.prepend (k := y) ⟨e.1,hy.2,(hs z e.2.2).2⟩
    exact ⟨V,hV.trans (insert_subset hy.1 hU),hV'⟩

private theorem segment_le {f : ℤ → Site} (hf : ∀ t, Adj (f t) (f (t+1)))
    {l r : ℤ} (hl : l ≤ r) (hs : ∀ t, l ≤ t → t ≤ r → S (f t)) :
    Path S (f l) (f r) := by
  have aux (n : ℕ) (hn : l + (n:ℤ) ≤ r) : Path S (f l) (f (l+n)) := by
    induction n with
    | zero => simpa using (nil (S := S) (f l))
    | succ n ih =>
      rw [Nat.cast_succ,← add_assoc]
      exact (ih (by omega)).trans (edge (hf _) (hs _ (by omega) (by omega))
        (hs _ (by omega) (by omega)))
  have he : l + ((r-l).toNat:ℤ) = r := by omega
  simpa only [he] using aux (r-l).toNat he.le

theorem segment {f : ℤ → Site} (hf : ∀ t, Adj (f t) (f (t+1)))
    {l r : ℤ} (hs : ∀ t, min l r ≤ t → t ≤ max l r → S (f t)) :
    Path S (f l) (f r) := by
  rcases le_total l r with h|h
  · rw [min_eq_left h,max_eq_right h] at hs
    exact segment_le hf h hs
  rw [min_eq_right h,max_eq_left h] at hs
  exact (segment_le hf h hs).symm

end Path

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Geometry
end
