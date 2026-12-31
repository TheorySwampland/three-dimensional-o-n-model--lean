module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Fragment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Enumeration, membership and exact sums for selected items on both sides of a cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room

open Metric MeasureTheory
open Volume (Space center dist_center)
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open scoped Classical

variable {A B : ℝ} {q s : Sphere} {w : Family} {i j : Item}
    {k : ℕ} {S : Finset Space} {z : Space}
variable {v : Family} {m n : ℕ} {t : Spacing} {x y : Point 2}

open Finset

variable {Y : Type} {T : Set (Y × Item)} {p : Y}

def selected (T : Set (Y × Item)) (p : Y) (w : Family) :=
  univ.filter fun i => (p,w.2 i) ∈ T

def back (T : Set (Y × Item)) (p : Y) (w : Family) :
    Fin (sift T p w).1 ↪o Fin w.1 :=
  (selected T p w).orderEmbOfFin rfl

theorem sift_back (T : Set (Y × Item)) (p : Y) (w : Family) (a : Fin (sift T p w).1) :
    (sift T p w).2 a = w.2 (back T p w a) := rfl

theorem back_mem (T : Set (Y × Item)) (p : Y) (w : Family) (a : Fin (sift T p w).1) :
    (p,w.2 (back T p w a)) ∈ T := by
  have he : univ.image (back T p w) = selected T p w :=
    (selected T p w).image_orderEmbOfFin_univ rfl
  exact (mem_filter.mp (show back T p w a ∈ selected T p w by
    rw [← he]; exact mem_image.mpr ⟨a,mem_univ _,rfl⟩)).2

theorem back_surj {a : Fin w.1} (h : (p,w.2 a) ∈ T) :
    ∃ j, back T p w j = a := by
  have he : univ.image (back T p w) = selected T p w :=
    (selected T p w).image_orderEmbOfFin_univ rfl
  obtain ⟨j,_,hj⟩ := mem_image.mp (show a ∈ univ.image (back T p w) by
    rw [he]; exact mem_filter.mpr ⟨mem_univ _,h⟩)
  exact ⟨j,hj⟩

theorem sum_sift (T : Set (Y × Item)) (p : Y) (w : Family) (f : Item → ℕ) :
    ∑ a, f ((sift T p w).2 a) = ∑ i, if (p,w.2 i) ∈ T then f (w.2 i) else 0 := by
  have he : univ.image (back T p w) = selected T p w :=
    (selected T p w).image_orderEmbOfFin_univ rfl
  rw [← sum_filter]
  change _ = ∑ i ∈ selected T p w, f (w.2 i)
  rw [← he,sum_image (back T p w).injective.injOn]
  rfl

theorem sift_card (T : Set (Y × Item)) (p : Y) (w : Family) :
    (sift T p w).1 = ∑ i, if (p,w.2 i) ∈ T then 1 else 0 := by
  simpa using sum_sift T p w (fun _ => 1)

theorem sieve_legal (hA : 0 ≤ A) (hl : Legal A B w.2) (f : Y → Item → Item)
    (h : ∀ a : Fin w.1, (p,w.2 a) ∈ T → Fragment A B (f p (w.2 a)) (w.2 a)) :
    Legal A B (each f p (sift T p w)).2 := by
  intro i j hij
  exact (h _ (back_mem T p w i)).free (h _ (back_mem T p w j)) hA
    (hl ((back T p w).injective.ne hij))

theorem sieve_spec (f : Y → Item → Item) (a : Fin (each f p (sift T p w)).1) :
    ∃ i : Fin w.1, (p,w.2 i) ∈ T ∧ (each f p (sift T p w)).2 a = f p (w.2 i) :=
  ⟨back T p w a,back_mem _ _ _ _,rfl⟩

theorem sieve_mem (f : Y → Item → Item) {a : Fin w.1} (h : (p,w.2 a) ∈ T) :
    ∃ i, (each f p (sift T p w)).2 i = f p (w.2 a) := by
  obtain ⟨i,hi⟩ := back_surj h
  exact ⟨i,congrArg (fun b => f p (w.2 b)) hi⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
