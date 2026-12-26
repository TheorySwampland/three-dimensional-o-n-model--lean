module

public import ONModel3D.StatisticalMechanics.Cylinder.Diagonal.Word
import Mathlib.Tactic

/-! A word split into cells of unequal lengths, with one observed layer in each cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Diagonal

open MeasureTheory PhaseDiagram
open scoped Matrix InnerProductSpace

variable {N L : ℕ+} {P : Type}

variable {X : Type} {m : ℕ}

def tape (a b : Fin m → ℕ) (f : Fin m → X → ℝ) : List (X → ℝ) :=
  (List.ofFn fun i => cell (a i) (b i) (f i)).flatten

theorem tape_succ (a b : Fin (m+1) → ℕ) (f : Fin (m+1) → X → ℝ) :
    tape a b f = cell (a 0) (b 0) (f 0) ++
      tape (fun i => a i.succ) (fun i => b i.succ) (fun i => f i.succ) := by
  rw [tape, List.ofFn_succ, List.flatten_cons]
  rfl

theorem tape_length (a b : Fin m → ℕ) (f : Fin m → X → ℝ) :
    (tape a b f).length = ∑ i, (a i + (b i+1)) := by
  induction m with
  | zero => simp [tape]
  | succ m ih => rw [tape_succ, List.length_append, cell_length, ih, Fin.sum_univ_succ]

theorem sum_before (f : Fin (m+1) → ℕ) (i : Fin m) :
    (∑ j ∈ Finset.Iio i.succ, f j) = f 0 + ∑ j ∈ Finset.Iio i, f j.succ := by
  have he {n : ℕ} (k : Fin n) :
      Finset.Iio k = Finset.univ.filter (fun j => j < k) := by ext; simp
  rw [he, he, Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ]
  simp

theorem read_tape (a b : Fin m → ℕ) (f : Fin m → X → ℝ) (σ : ℕ → X) :
    read (tape a b f) σ =
      ∏ i, f i (σ ((∑ j ∈ Finset.Iio i, (a j + (b j+1))) + a i)) := by
  induction m generalizing σ with
  | zero => simp [tape, read]
  | succ m ih =>
    rw [tape_succ, read_append, read_cell, cell_length, ih, Fin.prod_univ_succ]
    have hz : Finset.Iio (0 : Fin (m+1)) = ∅ := by
      ext i
      simp
    refine congrArg₂ (· * ·) (by simp [hz]) (Finset.prod_congr rfl fun i _ => ?_)
    rw [sum_before]
    exact congrArg (f i.succ) (congrArg σ (by omega))

variable [Fintype X] [DecidableEq X]

theorem word_tape (A : Matrix X X ℝ) (a b : Fin m → ℕ) (f : Fin m → X → ℝ) :
    word A (tape a b f) =
      (List.ofFn fun i => A ^ a i * Matrix.diagonal (f i) * A ^ (b i+1)).prod := by
  induction m with
  | zero => simp [tape, word]
  | succ m ih =>
    rw [tape_succ, word_append, word_cell, ih, List.ofFn_succ, List.prod_cons]

theorem trace_tape (A : Matrix X X ℝ) (a b : Fin m → ℕ) (f : Fin m → X → ℝ)
    {n : ℕ} [NeZero n] (hl : ∑ i, (a i + (b i+1)) = n) :
    (List.ofFn fun i => A ^ a i * Matrix.diagonal (f i) * A ^ (b i+1)).prod.trace =
      ∑ σ : Fin n → X, (∏ j, A (σ j) (σ (j+1))) *
        ∏ i, f i (σ (cyclic n ((∑ j ∈ Finset.Iio i, (a j + (b j+1))) + a i))) := by
  rw [← word_tape, word_trace A _ ((tape_length a b f).trans hl)]
  simp only [read_tape]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Diagonal
end
