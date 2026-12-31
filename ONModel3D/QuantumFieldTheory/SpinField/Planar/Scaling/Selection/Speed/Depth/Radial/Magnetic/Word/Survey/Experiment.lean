module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Signal.Code
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Erase.Tree

/-! Run each terminal report through the true iterated block channel
conditionally on the common initial cylinder. An independent reference
uses the very same unconditioned mark on two sites of this cylinder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Finset Reference
open Meet.Erase (inputs rows)
open UniqueCFT.Report (Law)
open Signal (Mark)
open Profile (Panel)
open scoped Classical

variable {A : Type} [Fintype A] {b : ℕ} (K : Channel b A)
    (Y : Signal.Mark → ℕ × Finset Site) (m : Fin 2 → A → ℝ)
    (w : List Signal.Mark)

abbrev Index (w : List Signal.Mark) := Fin w.length

def axis (d : ℕ) : Site := Pi.single 0 (d:ℤ)

def support (a : Signal.Mark) : Finset Site :=
  insert 0 (insert (axis a.2.1) (insert a.1 (inputs K (Y a).2 (Y a).1)))

def sites : Finset Site := univ.biUnion (fun i : Index w => support K Y (w.get i))

theorem included (i : Index w) : support K Y (w.get i) ⊆ sites K Y w :=
  subset_biUnion_of_mem (fun i : Index w => support K Y (w.get i)) (mem_univ i)

abbrev Record (Y : Signal.Mark → ℕ × Finset Site) (w : List Signal.Mark) (A : Type) :=
  ∀ i : Index w, ↥(Y (w.get i)).2 → A

def draw (i : Index w) (x : ↥(sites K Y w) → A) : Law (↥(Y (w.get i)).2 → A) :=
  rows K (Y (w.get i)).2 (Y (w.get i)).1 fun k =>
    x ⟨k.val,included K Y w i (by simp only [support,mem_insert]; exact .inr (.inr (.inr k.property)))⟩

def margin (o : Record Y w A) (i : Index w) (x : ↥(sites K Y w) → A) : ℝ :=
  (draw K Y w i x).mass (o i)

def joint (o : Record Y w A) (x : ↥(sites K Y w) → A) : ℝ :=
  ∏ i, margin K Y w o i x

def marker (i : Index w) (x : ↥(sites K Y w) → A) : ℝ :=
  m (w.get i).2.2 (x ⟨(w.get i).1,included K Y w i (by simp [support])⟩)

def reference (i : Index w) (x : ↥(sites K Y w) → A) : ℝ :=
  m 0 (x ⟨0,included K Y w i (by simp [support])⟩) *
  m 0 (x ⟨axis (w.get i).2.1,included K Y w i (by simp [support])⟩)

def panel : Panel A where
  sites := sites K Y w
  Ω := Record Y w A
  I := Index w
  atoms := univ
  legs := univ
  joint := joint K Y w
  marginal := margin K Y w
  marked o i x := margin K Y w o i x * marker K Y m w i x
  pair := reference K Y m w

theorem joint_pos (o : Record Y w A) (x : ↥(sites K Y w) → A) : 0 < joint K Y w o x :=
  prod_pos fun i _ => (draw K Y w i x).positive (o i)

theorem margin_pos (o : Record Y w A) (i : Index w) (x : ↥(sites K Y w) → A) :
    0 < margin K Y w o i x := (draw K Y w i x).positive (o i)

theorem joint_sum (x : ↥(sites K Y w) → A) : ∑ o, joint K Y w o x = 1 := by
  unfold joint margin
  rw [← Fintype.prod_sum]
  exact prod_eq_one fun i _ => (draw K Y w i x).total

theorem complete (i : (panel K Y m w).I) : i ∈ (panel K Y m w).legs := mem_univ (show Index w from i)

def enumerate : Index w ≃ ↥(panel K Y m w).legs :=
  ⟨fun i => ⟨i,mem_univ i⟩,fun i => i.val,fun _ => rfl,fun _ => rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
