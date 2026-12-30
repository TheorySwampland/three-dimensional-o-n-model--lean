module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Reading.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Transverse.Piece

/-! The finite list of windows read at all half-step positions.
Taking the common partition of this list ensures that every later
Boolean cut uses the same atoms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Reading

open Set Metric Real
open Physical (arc core hull north south first last)
open UniqueCFT.Geometry (angleWidth angleWidth_pos)

variable {n k l : ℕ} {s t a b κ : ℝ} {E F : Set ℂ} {f : Set ℂ → ℝ}

open Refined.Cell (Family Resolves envelope)
open Refined.Transverse (Circles)
open Physical (inner outer)

abbrev Slot (n : ℕ) := ↥(Finset.Ioc 0 (12*n-2))
abbrev Pair (n : ℕ) := Bool ⊕ Slot n
abbrev Position (n : ℕ) := Fin (32*n) × Pair n
abbrev Name (n : ℕ) := Bool ⊕ (Position n × Bool)

def left : Pair n → ℝ → Set ℂ
  | .inl false => north
  | .inl true => outer
  | .inr k => Physical.first n k.val

def right : Pair n → ℝ → Set ℂ
  | .inl false => south
  | .inl true => inner
  | .inr k => last n k.val

def start (i : Position n) (κ : ℝ) := roll (angle n i.1.val) (left i.2 κ)
def finish (i : Position n) (κ : ℝ) := roll (angle n i.1.val) (right i.2 κ)

def catalog (κ : ℝ) : Name n → Set ℂ
  | .inl false => core κ
  | .inl true => hull κ
  | .inr (i,false) => start i κ
  | .inr (i,true) => finish i κ

def IsArc (D : ℝ → Set ℂ) : Prop := ∃ a b : ℝ, D = arc a b

theorem IsArc.rolled {D : ℝ → Set ℂ} (h : IsArc D) (s : ℝ) :
    IsArc (fun κ => roll s (D κ)) := by
  obtain ⟨a,b,rfl⟩ := h
  exact ⟨a+s,b+s,funext (roll_arc s a b)⟩

theorem IsArc.family {D : ℝ → Set ℂ} (h : IsArc D) : Family D := by
  obtain ⟨a,b,rfl⟩ := h
  exact Family.arc a b

theorem IsArc.circles {D : ℝ → Set ℂ} (h : IsArc D) (hκ : κ ∈ Ioo (1:ℝ) 2) :
    Circles (frontier (D κ)) := by
  obtain ⟨a,b,rfl⟩ := h
  exact Circles.arc hκ a b

theorem arc_left (j : Pair n) : IsArc (left j) := by
  rcases j with (b|k)
  · cases b
    · exact ⟨0,4*angleWidth,rfl⟩
    exact (show IsArc (arc (8*angleWidth) (20*angleWidth)) from ⟨_,_,rfl⟩).rolled (π/4)
  exact ⟨π/2-k.val*Loop.arc n/2-Loop.arc n,π/2+k.val*Loop.arc n/2,rfl⟩

theorem arc_right (j : Pair n) : IsArc (right j) := by
  rcases j with (b|k)
  · cases b
    · exact ⟨8*angleWidth,12*angleWidth,rfl⟩
    exact (show IsArc (arc 0 (12*angleWidth)) from ⟨_,_,rfl⟩).rolled (π/4)
  exact ⟨π/2-k.val*Loop.arc n/2,π/2+k.val*Loop.arc n/2+Loop.arc n,rfl⟩

theorem arc_start (i : Position n) : IsArc (start i) :=
  (arc_left i.2).rolled (angle n i.1.val)

theorem arc_finish (i : Position n) : IsArc (finish i) :=
  (arc_right i.2).rolled (angle n i.1.val)

theorem catalog_open (hκ : κ ∈ Ioo (1:ℝ) 2) (i : Name n) :
    IsOpen (catalog κ i) := by
  rcases i with (b|⟨i,b⟩) <;> cases b
  · exact isOpen_ball
  · exact isOpen_ball
  · exact (arc_start i).family.nested.opened hκ
  exact (arc_finish i).family.nested.opened hκ

theorem catalog_inside (hκ : κ ∈ Ioo (1:ℝ) 2) (i : Name n) :
    catalog κ i ⊆ envelope κ := by
  apply Subset.trans _ (subset_closure.trans (Cell.hull_inside hκ))
  rcases i with (b|⟨i,b⟩) <;> cases b
  · exact subset_closure.trans (Physical.core_inside hκ)
  · exact Subset.rfl
  · exact (arc_start i).family.inside κ hκ
  exact (arc_finish i).family.inside κ hκ

theorem catalog_circles (hκ : κ ∈ Ioo (1:ℝ) 2) (i : Name n) :
    Circles (frontier (catalog κ i)) := by
  rcases i with (b|⟨i,b⟩) <;> cases b
  · exact Circles.ball _ (Physical.core_pos hκ)
  · exact Circles.ball _ (Physical.hull_pos hκ)
  · exact (arc_start i).circles hκ
  exact (arc_finish i).circles hκ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Reading
