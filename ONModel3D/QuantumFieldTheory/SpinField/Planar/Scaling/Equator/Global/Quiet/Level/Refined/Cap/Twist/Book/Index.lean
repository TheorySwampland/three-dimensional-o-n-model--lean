module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Book.Total
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel

/-! A finite coefficient list for the common-package cancellation.
The two disks have opposite signs. Each terminal increment is
subtracted and each intervening four-corner charge is added. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Book

open Finset

variable {k N : ℕ} {E F : Type*}

abbrev Index (k N : ℕ) :=
  Bool ⊕ Fin (count k N) ⊕ ((n : Fin (N+1)) × Fin (count k n.val))

def sign : Index k N → ℝ
  | .inl true => 1
  | .inl false => -1
  | .inr (.inl _) => -1
  | .inr (.inr _) => 1

def entry (x y : E) (leaf : ℕ → E) (fee : ℕ → ℕ → E) : Index k N → E
  | .inl true => y
  | .inl false => x
  | .inr (.inl j) => leaf j.val
  | .inr (.inr ⟨n,j⟩) => fee n.val j.val

theorem apply_entry (g : E → F) (x y : E) (leaf : ℕ → E) (fee : ℕ → ℕ → E)
    (i : Index k N) :
    g (entry x y leaf fee i) =
      entry (g x) (g y) (fun j => g (leaf j)) (fun n j => g (fee n j)) i := by
  rcases i with (i|j|⟨n,j⟩)
  · cases i <;> rfl
  · rfl
  rfl

theorem sum [AddCommGroup E] [Module ℝ E] (k N : ℕ) (x y : E)
    (a : ℕ → E) (b : ℕ → ℕ → E) :
    ∑ i : Index k N, sign i • entry x y a b i = y - x - total k N a b := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_bool,Fintype.sum_sigma]
  simp only [sign,entry,one_smul,neg_smul,sum_neg_distrib,total,
    Fin.sum_univ_eq_sum_range]
  rw [← Fin.sum_univ_eq_sum_range (fun n => ∑ j ∈ range (count k n), b n j) (N+1)]
  abel

theorem cancel (k N : ℕ) (g : E → ℝ) (x y : E) (a : ℕ → E) (b : ℕ → ℕ → E)
    (h : g y - g x = total k N (fun j => g (a j)) (fun n j => g (b n j))) :
    ∑ i : Index k N, sign i * g (entry x y a b i) = 0 := by
  simp only [← smul_eq_mul,apply_entry g,sum,h,sub_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Book
end
