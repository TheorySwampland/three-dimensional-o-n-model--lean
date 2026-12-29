module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Walk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.Path.Definition
import Mathlib.Data.List.OfFn

/-! Ordered matrix words paired and summed one time interval at a time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality.Path

open Matrix
open scoped Kronecker

variable {J R S S' : Type} [Fintype J] [DecidableEq J]

def word (D : S → Matrix J J ℂ) (V : ℕ → Matrix J J ℂ)
    {l : ℕ} (w : Fin l → S) : Matrix J J ℂ :=
  (List.ofFn (fun t => V t.val * D (w t))).prod

theorem walk_eq (C : R → Matrix J J ℂ) (D : S → Matrix J J ℂ) (V : ℕ → Matrix J J ℂ)
    {l : ℕ} (w : Chain R S l) :
    walk C D V w = C w.1 * word D V w.2.1 * V l * C w.2.2 := by
  simp only [walk, trail, word, mul_assoc]

theorem word_append (D : S → Matrix J J ℂ) (V : ℕ → Matrix J J ℂ)
    {a b : ℕ} (x : Fin a → S) (y : Fin b → S) :
    word D V (Fin.append x y) =
    word D V x * word D (fun t => V (a+t)) y := by
  rw [word, List.ofFn_add, List.prod_append]
  simp only [word, Fin.append_left', Fin.append_right, Fin.val_castLE, Fin.val_natAdd]

def tensor (X Y : Matrix J J ℂ) : Matrix (J × J) (J × J) ℂ :=
  X ⊗ₖ Y.map (starRingEnd ℂ)

omit [DecidableEq J] in
theorem tensor_mul (A B C D : Matrix J J ℂ) :
    tensor (A * B) (C * D) = tensor A C * tensor B D := by
  simp only [tensor, Matrix.map_mul, Matrix.mul_kronecker_mul]

theorem word_tensor (D : S → Matrix J J ℂ) (E : S' → Matrix J J ℂ)
    (V V' : ℕ → Matrix J J ℂ) {l : ℕ} (x : Fin l → S) (y : Fin l → S') :
    tensor (word D V x) (word E V' y) =
      word (fun z : S × S' => tensor (D z.1) (E z.2)) (fun t => tensor (V t) (V' t))
        (fun t => (x t,y t)) := by
  induction l generalizing V V' with
  | zero =>
    simp only [word, List.ofFn_zero, List.prod_nil, tensor]
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_kronecker_one]
  | succ l ih =>
    simp only [word, List.ofFn_succ, List.prod_cons, Fin.val_zero, Fin.val_succ, tensor_mul]
    congr 1
    exact ih (fun t => V (t+1)) (fun t => V' (t+1)) (fun t => x t.succ) (fun t => y t.succ)

theorem sum_prod {R : Type*} [Semiring R] {A : Type*} [Fintype A]
    (l : ℕ) (F : Fin l → A → R) :
    (∑ w : Fin l → A, (List.ofFn (fun i => F i (w i))).prod) =
      (List.ofFn (fun i => ∑ a : A, F i a)).prod := by
  induction l with
  | zero => simp only [List.ofFn_zero, List.prod_nil, Fintype.sum_unique]
  | succ l ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (l+1) => A)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, List.ofFn_succ, List.prod_cons, Fin.cons_zero, Fin.cons_succ,
      ← Finset.mul_sum, ih, ← Finset.sum_mul]

theorem sum_word {A : Type*} [Fintype A] {l : ℕ}
    (D : Fin l → A → Matrix J J ℂ) (V : ℕ → Matrix J J ℂ) :
    (∑ w : Fin l → A, (List.ofFn (fun i => V i.val * D i (w i))).prod) =
      (List.ofFn (fun i => V i.val * ∑ a : A, D i a)).prod := by
  rw [sum_prod l (fun i a => V i.val * D i a)]
  simp only [Matrix.mul_sum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality.Path
end
