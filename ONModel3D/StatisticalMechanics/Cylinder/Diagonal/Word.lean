module

public import ONModel3D.StatisticalMechanics.Cylinder.Diagonal.Energy
import Mathlib.Tactic

/-! A finite row of observables, with arbitrary stretches of identity marks, gives a real matrix word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Diagonal

open MeasureTheory PhaseDiagram
open scoped Matrix InnerProductSpace

variable {N L : ℕ+} {P : Type}

variable {X : Type}

/-- Consecutive layer marks read along a forward path. -/
def read : List (X → ℝ) → (ℕ → X) → ℝ
  | [], _ => 1
  | f :: l, σ => f (σ 0) * read l (fun i => σ (i+1))

theorem read_prod (l : List (X → ℝ)) (σ : ℕ → X) :
    read l σ = ∏ i : Fin l.length, l.get i (σ i.val) := by
  induction l generalizing σ with
  | nil => simp [read]
  | cons f l ih =>
    rw [read, ih]
    exact (Fin.prod_univ_succ (fun i : Fin (l.length + 1) => (f :: l).get i (σ i.val))).symm

theorem read_append (l m : List (X → ℝ)) (σ : ℕ → X) :
    read (l ++ m) σ = read l σ * read m (fun i => σ (i + l.length)) := by
  induction l generalizing σ with
  | nil => simp [read]
  | cons f l ih =>
    rw [List.cons_append, read, ih, read, List.length_cons, mul_assoc]
    rfl

theorem read_replicate (n : ℕ) (σ : ℕ → X) :
    read (List.replicate n (fun _ => 1)) σ = 1 := by
  induction n generalizing σ with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, read, ih, one_mul]

def cell (a b : ℕ) (f : X → ℝ) : List (X → ℝ) :=
  List.replicate a (fun _ => 1) ++ f :: List.replicate b (fun _ => 1)

theorem cell_length (a b : ℕ) (f : X → ℝ) : (cell a b f).length = a + (b+1) := by
  simp [cell]

theorem read_cell (a b : ℕ) (f : X → ℝ) (σ : ℕ → X) : read (cell a b f) σ = f (σ a) := by
  rw [cell, read_append, read_replicate, one_mul, read, read_replicate, mul_one,
    List.length_replicate, zero_add]

variable [Fintype X] [DecidableEq X]

def word (A : Matrix X X ℝ) (l : List (X → ℝ)) : Matrix X X ℝ :=
  (l.map (fun f => Matrix.diagonal f * A)).prod

theorem word_append (A : Matrix X X ℝ) (l m : List (X → ℝ)) :
    word A (l ++ m) = word A l * word A m := by simp [word]

theorem word_replicate (A : Matrix X X ℝ) (n : ℕ) :
    word A (List.replicate n (fun _ => 1)) = A^n := by
  simp [word, Matrix.diagonal_one]

theorem word_cell (A : Matrix X X ℝ) (a b : ℕ) (f : X → ℝ) :
    word A (cell a b f) = A^a * Matrix.diagonal f * A^(b+1) := by
  have h (l : List (X → ℝ)) : word A (f :: l) = Matrix.diagonal f * A * word A l := rfl
  rw [cell, word_append, word_replicate, h, word_replicate, pow_succ']
  simp only [mul_assoc]

theorem word_trace (A : Matrix X X ℝ) (l : List (X → ℝ))
    {n : ℕ} [NeZero n] (hl : l.length = n) :
    (word A l).trace = ∑ σ : Fin n → X,
      (∏ i, A (σ i) (σ (i+1))) * read l (fun j => σ (cyclic n j)) := by
  subst n
  have he : word A l = (List.ofFn fun i => Matrix.diagonal (l.get i) * A).prod := by
    conv_lhs => rw [word, ← List.ofFn_get l, List.map_ofFn]
    rfl
  rw [he, trace_word]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Matrix.diagonal_mul, Finset.prod_mul_distrib, read_prod, cyclic_val, mul_comm]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Diagonal
end
