module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Model
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Block

/-! # Reading arbitrary cell markings in either spatial direction -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess

open Matrix
open scoped ComplexOrder Matrix


abbrev Box (S : Type*) (k l : ℕ) := Fin (k+1) → Fin (l+1) → S
abbrev Mark (S : Type*) (k l m n : ℕ) := ZMod m → ZMod n → Box S k l → ℂ

variable {S : Type*} {k l m n : ℕ} [NeZero m] [NeZero n]

def view (x : Field S (m*(k+1)) (n*(l+1))) (a : ZMod m) (b : ZMod n) : Box S k l :=
  fun i j => x (cell m (k+1) (a,i)) (cell n (l+1) (b,j))

def read (F : Mark S k l m n) (x : Field S (m*(k+1)) (n*(l+1))) :=
  ∏ a, ∏ b, F a b (view x a b)

def markFlip (F : Mark S k l m n) : Mark S l k n m :=
  fun b a z => F a b (fun i j => z j i)

omit [NeZero m] [NeZero n] in
theorem markFlip_twice (F : Mark S k l m n) : markFlip (markFlip F) = F := rfl

theorem read_flip (F : Mark S k l m n) (x : Field S (m*(k+1)) (n*(l+1))) :
    read (markFlip F) (Model.flip x) = read F x := by
  rw [read,read,Finset.prod_comm]
  rfl

def line (F : ZMod n → Box S k l → ℂ) (x : Fin (k+1) → ZMod (n*(l+1)) → S) :=
  ∏ b, F b (fun i j => x i (cell n (l+1) (b,j)))

theorem line_one : line (1 : ZMod n → Box S k l → ℂ) = 1 := by
  funext x
  simp [line]

namespace Model

variable [Fintype S] (D : Model S)

def total (F : Mark S k l m n) :=
  ∑ x : Field S (m*(k+1)) (n*(l+1)), (D.path x : ℂ) * read F x

theorem total_flip (F : Mark S k l m n) : D.total (markFlip F) = D.total F := by
  symm
  exact Fintype.sum_equiv Model.flip _ _ fun x => by rw [read_flip,path_flip]

theorem total_one :
    D.total (1 : Mark S k l m n) =
      ∑ x : Field S (m*(k+1)) (n*(l+1)), (D.path x : ℂ) := by
  simp only [total,read,Pi.one_apply,Finset.prod_const_one,mul_one]

variable [DecidableEq S]

def strip (k l n : ℕ) [NeZero n] :=
  column (D.kernel_pos (n*(l+1))) k

theorem total_eq (F : Mark S k l m n) :
    D.total F = (D.strip k l n).partition (fun a => line (F a)) := by
  rw [total,strip,column_partition]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [path_eq,Complex.ofReal_prod]
  rfl

theorem total_eq_one :
    D.total (1 : Mark S k l m n) = (D.strip k l n).partition (n := m) 1 := by
  rw [D.total_eq]
  apply congrArg (D.strip k l n).partition
  funext a
  exact line_one

end Model

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess
end
