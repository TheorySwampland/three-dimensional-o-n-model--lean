module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Window.Definition

/-! The two exterior samples form a linear average. Under the exterior
hypothesis all estimates may be checked on admissible target words. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd

open Replica.Free (Dose)
open Cloud

variable (P N : List Dose)

theorem exterior_add (F G : List Site → List Site → ℝ) :
    exterior P N (fun X Y => F X Y + G X Y) = exterior P N F + exterior P N G := by
  simp only [exterior,sample_add]

theorem exterior_sub (F G : List Site → List Site → ℝ) :
    exterior P N (fun X Y => F X Y - G X Y) = exterior P N F - exterior P N G := by
  simp only [exterior,sample_sub]

theorem exterior_mul (F : List Site → List Site → ℝ) (c : ℝ) :
    exterior P N (fun X Y => F X Y * c) = exterior P N F * c := by
  simp only [exterior,sample_mul]

theorem exterior_const_mul (c : ℝ) (F : List Site → List Site → ℝ) :
    exterior P N (fun X Y => c * F X Y) = c * exterior P N F := by
  simp only [exterior,sample_const_mul]

theorem exterior_div (F : List Site → List Site → ℝ) (c : ℝ) :
    exterior P N (fun X Y => F X Y / c) = exterior P N F / c := by
  simp only [div_eq_mul_inv,exterior_mul]

theorem exterior_sum {I : Type} (s : Finset I) (F : I → List Site → List Site → ℝ) :
    exterior P N (fun X Y => ∑ i ∈ s, F i X Y) = ∑ i ∈ s, exterior P N (F i) := by
  unfold exterior
  simp_rw [sample_sum N s (fun i Y => F i _ Y)]
  exact sample_sum P s (fun i X => sample N (F i X))

variable {P N} {n d : ℕ} {H B C : ℝ} {F G : List Site → List Site → ℝ}

theorem exterior_congr (h : ∀ X Y, Picks P X → Picks N Y → F X Y = G X Y) :
    exterior P N F = exterior P N G :=
  sample_congr fun X hX => sample_congr fun Y hY => h X Y hX hY

theorem Exterior.mono (ht : Exterior n H B d P N)
    (h : ∀ X Y, Target n H B d X Y → F X Y ≤ G X Y) :
    exterior P N F ≤ exterior P N G :=
  sample_mono ht.plus.pos fun X hX => sample_mono ht.minus.pos fun Y hY =>
    h X Y (ht.target X Y hX hY)

theorem Exterior.const (ht : Exterior n H B d P N) (c : ℝ) :
    exterior P N (fun _ _ => c) = c := by
  simp only [exterior,sample_const ht.minus,sample_const ht.plus]

theorem Exterior.abs_le (ht : Exterior n H B d P N) (F : List Site → List Site → ℝ) :
    |exterior P N F| ≤ exterior P N (fun X Y => |F X Y|) :=
  (abs_sample_le ht.plus.pos _).trans
    (sample_mono ht.plus.pos fun X _ => abs_sample_le ht.minus.pos (F X))

theorem Exterior.bound (ht : Exterior n H B d P N)
    (h : ∀ X Y, Target n H B d X Y → |F X Y| ≤ C) :
    |exterior P N F| ≤ C :=
  (ht.abs_le F).trans ((ht.mono (G := fun _ _ => C) h).trans_eq (ht.const C))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd
