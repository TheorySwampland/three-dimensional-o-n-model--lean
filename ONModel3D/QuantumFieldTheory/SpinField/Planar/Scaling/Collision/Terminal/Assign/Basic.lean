module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe.Assign.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Mean.Zero

/-! Each occurrence has its own Boolean assignment. Separating the two
ordered subwords preserves the order in each part of a concatenation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal

open Replica (tags)
open Replica.Probe (assign)

variable {I : Type}

theorem tags_cons (b c : Bool) (x : I) (p : List (Bool × I)) :
    tags b ((c,x) :: p) = if c = b then x :: tags b p else tags b p := by
  by_cases e : c = b <;> simp [tags, e]

theorem tags_append (b : Bool) (p q : List (Bool × I)) :
    tags b (p ++ q) = tags b p ++ tags b q := by
  simp only [tags, List.filter_append, List.map_append]

theorem tags_length_add (p : List (Bool × I)) :
    (tags true p).length + (tags false p).length = p.length := by
  induction p with
  | nil => rfl
  | cons u p ih =>
    rcases u with ⟨(_ | _), x⟩ <;> simp [tags_cons] <;> omega

theorem tags_false_length (p : List (Bool × I)) :
    (tags false p).length = p.length - (tags true p).length := by
  have := tags_length_add p
  omega

theorem assign_cons (x : I) (p : List I) (c : Bool) (σ : Fin p.length → Bool) :
    assign (x :: p) (Fin.cons (α := fun _ : Fin (p.length + 1) => Bool) c σ) =
      (c,x) :: assign p σ := by
  unfold assign
  rw [List.ofFn_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, List.get_cons_zero]
  rfl

theorem sum_assign_nil (G : List (Bool × I) → ℝ) :
    (∑ σ, G (assign [] σ)) = G [] := by
  change (∑ σ : Fin 0 → Bool, G (assign [] σ)) = _
  rw [Fintype.sum_unique]
  rfl

theorem sum_assign_cons (x : I) (p : List I) (G : List (Bool × I) → ℝ) :
    (∑ σ, G (assign (x :: p) σ)) =
      (∑ σ, G ((false,x) :: assign p σ)) + (∑ σ, G ((true,x) :: assign p σ)) := by
  change (∑ σ : Fin (p.length + 1) → Bool, G (assign (x :: p) σ)) = _
  rw [← (Fin.consEquiv fun _ : Fin (p.length + 1) => Bool).sum_comp,
    Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  simp only [Fin.consEquiv_apply, assign_cons]

theorem sum_assign_append (p q : List I) (G : List (Bool × I) → ℝ) :
    (∑ σ, G (assign (p ++ q) σ)) = ∑ σ, ∑ τ, G (assign p σ ++ assign q τ) := by
  induction p generalizing G with
  | nil =>
    rw [List.nil_append, sum_assign_nil (fun s => ∑ τ, G (s ++ assign q τ))]
    rfl
  | cons x p ih =>
    rw [List.cons_append, sum_assign_cons, ih (fun s => G ((false,x) :: s)),
      ih (fun s => G ((true,x) :: s)), sum_assign_cons x p (fun s => ∑ τ, G (s ++ assign q τ))]
    simp only [List.cons_append]

theorem sum_tags_append (p q : List I) (H : List I → List I → ℝ) :
    (∑ σ, H (tags true (assign (p ++ q) σ)) (tags false (assign (p ++ q) σ))) =
      ∑ σ, ∑ τ, H (tags true (assign p σ) ++ tags true (assign q τ))
        (tags false (assign p σ) ++ tags false (assign q τ)) := by
  rw [sum_assign_append p q (fun s => H (tags true s) (tags false s))]
  simp only [tags_append]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal
