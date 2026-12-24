module

public import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Lattice
import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Potential
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-! The bonds leaving a joined set whose complement is joined are connected
through unit squares. A class of crossing bonds closed under common squares
is a closed field modulo two, hence a cut, continuity/road.md section 3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry

open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Classical

variable {S : Set Site} {x y : Site} {e f : LatticeBond}

/-- The bonds with exactly one end in the set. -/
def crossing (S : Set Site) : Set LatticeBond := {e | ¬ (e.1 ∈ S ↔ target e ∈ S)}

/-- The four bonds of a unit square. -/
def square (x : Site) (i j : Fin 3) : Set LatticeBond :=
  {(x,i), (x + Pi.single i 1, j), (x,j), (x + Pi.single j 1, i)}

/-- Two crossing bonds on a common unit square. -/
def Share (S : Set Site) (e f : LatticeBond) : Prop :=
  f ∈ crossing S ∧ ∃ x i j, i ≠ j ∧ e ∈ square x i j ∧ f ∈ square x i j

/-- The number of ends modulo two. -/
private def side (S : Set Site) (x : Site) : ZMod 2 := if x ∈ S then 1 else 0

private theorem side_crossing (S : Set Site) (e : LatticeBond) :
    (if e ∈ crossing S then (1 : ZMod 2) else 0) = side S e.1 + side S (target e) := by
  unfold side crossing
  by_cases h : e.1 ∈ S <;> by_cases h' : target e ∈ S <;> simp [h, h']; decide

private theorem class_closed (F : Set LatticeBond) (hF : F ⊆ crossing S)
    (hs : ∀ e ∈ F, ∀ f, Share S e f → f ∈ F) :
    CurlFree fun x i => if (x,i) ∈ F then (1 : ZMod 2) else 0 := by
  intro x i j
  rcases eq_or_ne i j with rfl | hij
  · rfl
  by_cases h : ∃ e ∈ F, e ∈ square x i j
  · obtain ⟨e, he, hx⟩ := h
    have hh (f : LatticeBond) (hf : f ∈ square x i j) :
        (if f ∈ F then (1 : ZMod 2) else 0) = side S f.1 + side S (target f) := by
      rw [← side_crossing]
      have : f ∈ F ↔ f ∈ crossing S := ⟨fun h => hF h, fun h => hs e he f ⟨h, x, i, j, hij, hx, hf⟩⟩
      simp only [this]
    have hc : x + Pi.single i 1 + Pi.single j 1 = x + Pi.single j 1 + Pi.single i (1:ℤ) :=
      add_right_comm _ _ _
    beta_reduce
    rw [hh (x,i) (by simp [square]), hh (x + Pi.single i 1,j) (by simp [square]),
      hh (x,j) (by simp [square]), hh (x + Pi.single j 1,i) (by simp [square])]
    simp only [target, hc]
    generalize side S x = a
    generalize side S (x + Pi.single i 1) = b
    generalize side S (x + Pi.single j 1) = c
    generalize side S (x + Pi.single j 1 + Pi.single i 1) = d
    revert a b c d
    decide
  · have hh (f : LatticeBond) (hf : f ∈ square x i j) :
        (if f ∈ F then (1 : ZMod 2) else 0) = 0 := ite_eq_right fun hF => h ⟨f, hF, hf⟩
    beta_reduce
    rw [hh (x,i) (by simp [square]), hh (x + Pi.single i 1,j) (by simp [square]),
      hh (x,j) (by simp [square]), hh (x + Pi.single j 1,i) (by simp [square])]

/-- The boundary of a joined set with joined complement is connected through
unit squares. Neither set needs to be finite. -/
theorem crossing_connected (hS : Joined S) (hS' : Joined Sᶜ) (he : e ∈ crossing S)
    (hf : f ∈ crossing S) : Relation.ReflTransGen (Share S) e f := by
  by_contra hn
  obtain ⟨F, hF⟩ : ∃ F : Set LatticeBond, ∀ f, f ∈ F ↔
      f ∈ crossing S ∧ Relation.ReflTransGen (Share S) e f := ⟨{f | _}, fun _ => Iff.rfl⟩
  obtain ⟨g, hg⟩ := exists_potential (class_closed F (fun _ h => ((hF _).mp h).1)
    fun a ha b hb => (hF _).mpr ⟨hb.1, ((hF _).mp ha).2.tail hb⟩)
  have hb (b : LatticeBond) : g (target b) = g b.1 + if b ∈ F then (1 : ZMod 2) else 0 := hg b.1 b.2
  have flat {A : Set Site} (hA : Joined A) (hc : ∀ b ∈ within A, b ∉ crossing S) :
      ∀ x ∈ A, ∀ y ∈ A, g x = g y := by
    intro x hx y hy
    refine (reachable_inside (P := {z | g x = g z}) (hA x hx y hy) rfl fun u hu v hv => ?_)
    obtain ⟨b, hb', h⟩ := Scalar.graph_adj.mp hv
    have he : g (target b) = g b.1 := by
      rw [hb, ite_eq_right fun h => hc b hb' ((hF _).mp h).1, add_zero]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Eq.trans hu he.symm
    · exact Eq.trans hu he
  have h₁ := flat hS fun b hb hc => hc (iff_of_true hb.1 hb.2)
  have h₂ := flat hS' fun b hb hc => hc (iff_of_false hb.1 hb.2)
  have hu : e ∈ F := (hF _).mpr ⟨he, .refl⟩
  have hv : f ∉ F := fun h => hn ((hF _).mp h).2
  have hge := hb e
  have hgf := hb f
  rw [ite_eq_left hu] at hge
  rw [ite_eq_right hv, add_zero] at hgf
  have key : g (target e) = g e.1 := by
    by_cases hes : e.1 ∈ S
    · have het : target e ∉ S := fun h => he (iff_of_true hes h)
      by_cases hfs : f.1 ∈ S
      · have hft : target f ∉ S := fun h => hf (iff_of_true hfs h)
        rw [h₁ _ hes _ hfs, h₂ _ het _ hft, hgf]
      · have hft : target f ∈ S := by_contra fun h => hf (iff_of_false hfs h)
        rw [h₁ _ hes _ hft, h₂ _ het _ hfs, hgf]
    · have het : target e ∈ S := by_contra fun h => he (iff_of_false hes h)
      by_cases hfs : f.1 ∈ S
      · have hft : target f ∉ S := fun h => hf (iff_of_true hfs h)
        rw [h₂ _ hes _ hft, h₁ _ het _ hfs, hgf]
      · have hft : target f ∈ S := by_contra fun h => hf (iff_of_false hfs h)
        rw [h₂ _ hes _ hfs, h₁ _ het _ hft, hgf]
  rw [key] at hge
  exact one_ne_zero (left_eq_add.mp hge)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry
end
