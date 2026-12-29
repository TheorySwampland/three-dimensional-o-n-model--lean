module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Frame.Discrete.Fiber
import Mathlib.Tactic.FinCases

/-! The discrete support inherits four unique completions and the three pair-split rectangle laws. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame

open MeasureTheory Set
open Recovery.Plane.Arm.Product (combine)
open scoped Classical

variable {X : Type*} [MeasurableSpace X] {P : Fin 4 → Measure X} {ℓ : Fin 4 → X → ℕ}
    [∀ i, IsProbabilityMeasure (P i)] {S : Set (Fin 4 → X)} {t : Table}

private def slots (a : Atom P ℓ 0) (b : Atom P ℓ 1) (c : Atom P ℓ 2) (d : Atom P ℓ 3)
    (i : Fin 4) : Atom P ℓ i :=
  Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d (fun j => Fin.elim0 j)))) i

omit [∀ i, IsProbabilityMeasure (P i)] in
private theorem slots_values (a : Atom P ℓ 0) (b : Atom P ℓ 1) (c : Atom P ℓ 2) (d : Atom P ℓ 3) :
    (fun i => (slots a b c d i).val) = ![a.val,b.val,c.val,d.val] := by
  funext i
  fin_cases i <;> rfl

private theorem complete_slots (hℓ : ∀ i, Measurable (ℓ i)) (hS : MeasurableSet S)
    (hmatch : ∀ᵐ x ∂Measure.pi P, x ∈ S ↔ t (fun i => ℓ i (x i)) = true)
    (hpos : ∀ i, PositiveFibers P S i) (hatom : ∀ i, SingletonAtoms P ℓ S i)
    (i : Fin 4) (q : ∀ j, Atom P ℓ j) :
    ∃! n : Atom P ℓ i, t (Function.update (fun j => (q j).val) i n.val) = true := by
  refine (existsUnique_congr fun n => ?_).mp
    (complete_at hℓ i (match_rows hℓ hS hmatch {i}) (hpos i) (hatom i) (fun j => q j.val))
  have hword : combine ({i} : Set (Fin 4)) (fun _ => n.val) (fun j => (q j.val).val) =
      Function.update (fun j => (q j).val) i n.val := by
    funext j
    rw [combine_apply]
    by_cases hj : j = i <;> simp [hj]
  rw [hword]

theorem discrete_completion (hℓ : ∀ i, Measurable (ℓ i)) (hS : MeasurableSet S)
    (hmatch : ∀ᵐ x ∂Measure.pi P, x ∈ S ↔ t (fun i => ℓ i (x i)) = true)
    (hpos : ∀ i, PositiveFibers P S i) (hatom : ∀ i, SingletonAtoms P ℓ S i) :
    UniqueCompletion (discrete (P := P) (ℓ := ℓ) t) := by
  let seed (i : Fin 4) := (atom_nonempty (P := P) (ℓ := ℓ) i).some
  constructor
  · intro b c d
    refine (existsUnique_congr fun a => ?_).mp
      (complete_slots hℓ hS hmatch hpos hatom 0 (slots (seed 0) b c d))
    unfold discrete
    rw [slots_values]
    refine iff_of_eq (congrArg (fun q => t q = true) ?_)
    funext j
    fin_cases j <;> rfl
  · intro a c d
    refine (existsUnique_congr fun b => ?_).mp
      (complete_slots hℓ hS hmatch hpos hatom 1 (slots a (seed 1) c d))
    unfold discrete
    rw [slots_values]
    refine iff_of_eq (congrArg (fun q => t q = true) ?_)
    funext j
    fin_cases j <;> rfl
  · intro a b d
    refine (existsUnique_congr fun c => ?_).mp
      (complete_slots hℓ hS hmatch hpos hatom 2 (slots a b (seed 2) d))
    unfold discrete
    rw [slots_values]
    refine iff_of_eq (congrArg (fun q => t q = true) ?_)
    funext j
    fin_cases j <;> rfl
  · intro a b c
    refine (existsUnique_congr fun d => ?_).mp
      (complete_slots hℓ hS hmatch hpos hatom 3 (slots a b c (seed 3)))
    unfold discrete
    rw [slots_values]
    refine iff_of_eq (congrArg (fun q => t q = true) ?_)
    funext j
    fin_cases j <;> rfl

private def mixed (I : Set (Fin 4)) (x y : Quad) : Quad :=
  combine I (fun i => x i.val) (fun i => y i.val)

private theorem mixed_self (I : Set (Fin 4)) (x : Quad) : mixed I x x = x := by
  funext i
  simp [mixed, combine_apply]

private theorem mixed_ab (x y : Quad) :
    mixed {0,1} x y = ![x 0,x 1,y 2,y 3] := by
  funext i
  fin_cases i <;> simp [mixed, combine_apply]

private theorem mixed_ac (x y : Quad) :
    mixed {0,2} x y = ![x 0,y 1,x 2,y 3] := by
  funext i
  fin_cases i <;> simp [mixed, combine_apply]

private theorem mixed_ad (x y : Quad) :
    mixed {0,3} x y = ![x 0,y 1,y 2,x 3] := by
  funext i
  fin_cases i <;> simp [mixed, combine_apply]

private theorem rectangle_slots (hℓ : ∀ i, Measurable (ℓ i)) (hS : MeasurableSet S)
    (hmatch : ∀ᵐ x ∂Measure.pi P, x ∈ S ↔ t (fun i => ℓ i (x i)) = true)
    {I : Set (Fin 4)} (hslice : SliceAgreement P S I)
    (x y : ∀ i, Atom P ℓ i)
    (h₁ : t (fun i => (x i).val) = true)
    (h₂ : t (mixed I (fun i => (y i).val) (fun i => (x i).val)) = true)
    (h₃ : t (mixed I (fun i => (x i).val) (fun i => (y i).val)) = true) :
    t (fun i => (y i).val) = true := by
  have h := rectangle_at (match_rows hℓ hS hmatch I) hslice
    (fun i => x i.val) (fun i => y i.val) (fun i => x i.val) (fun i => y i.val)
  have hx : t (mixed I (fun i => (x i).val) (fun i => (x i).val)) = true := by
    rwa [mixed_self]
  have hy : t (mixed I (fun i => (y i).val) (fun i => (y i).val)) = true := h hx h₂ h₃
  rwa [mixed_self] at hy

theorem discrete_rectangular (hℓ : ∀ i, Measurable (ℓ i)) (hS : MeasurableSet S)
    (hmatch : ∀ᵐ x ∂Measure.pi P, x ∈ S ↔ t (fun i => ℓ i (x i)) = true)
    (hslice : ∀ I : Set (Fin 4), I.Nonempty → I ≠ univ → SliceAgreement P S I) :
    Rectangular (discrete (P := P) (ℓ := ℓ) t) := by
  have hproper (i j : Fin 4) (k : Fin 4) (hi : k ≠ i) (hj : k ≠ j) :
      ({i,j} : Set (Fin 4)) ≠ univ := by
    intro he
    have hk : k ∈ ({i,j} : Set (Fin 4)) := he.symm ▸ mem_univ k
    simp [hi,hj] at hk
  constructor
  · intro a a' b b' c c' d d' h₁ h₂ h₃
    have h := rectangle_slots hℓ hS hmatch
      (hslice {0,1} ⟨0,by simp⟩ (hproper 0 1 2 (by decide) (by decide)))
      (slots a b c d) (slots a' b' c' d')
    simp only [slots_values, mixed_ab, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three] at h
    exact h h₁ h₂ h₃
  · intro a a' b b' c c' d d' h₁ h₂ h₃
    have h := rectangle_slots hℓ hS hmatch
      (hslice {0,2} ⟨0,by simp⟩ (hproper 0 2 1 (by decide) (by decide)))
      (slots a b c d) (slots a' b' c' d')
    simp only [slots_values, mixed_ac, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three] at h
    exact h h₁ h₂ h₃
  · intro a a' b b' c c' d d' h₁ h₂ h₃
    have h := rectangle_slots hℓ hS hmatch
      (hslice {0,3} ⟨0,by simp⟩ (hproper 0 3 1 (by decide) (by decide)))
      (slots a b c d) (slots a' b' c' d')
    simp only [slots_values, mixed_ad, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three] at h
    exact h h₁ h₂ h₃

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame
end
