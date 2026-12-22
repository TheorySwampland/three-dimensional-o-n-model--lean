module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Wick.Increment
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Two independent sets of labels for the conjugate and
holomorphic copies. Their deletion operators all commute. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Wick

open scoped ComplexConjugate
variable {I : Type} [DecidableEq I] [Fintype I]

abbrev Pair (I : Type) := (Finset I × Finset I) → ℂ
abbrev Operator (I : Type) [Fintype I] := Pair I →L[ℂ] Pair I

def pair (z u : Vec I) : Pair I := fun p => conj (z p.1) * u p.2

def left (i : I) : Operator I := LinearMap.toContinuousLinearMap
  { toFun := fun x p => if i ∈ p.1 then x (p.1.erase i,p.2) else 0
    map_add' := by intro x y; funext p; simp only [Pi.add_apply]; split <;> simp
    map_smul' := by intro a x; funext p; simp only [Pi.smul_apply,RingHom.id_apply]; split <;> simp }

def right (i : I) : Operator I := LinearMap.toContinuousLinearMap
  { toFun := fun x p => if i ∈ p.2 then x (p.1,p.2.erase i) else 0
    map_add' := by intro x y; funext p; simp only [Pi.add_apply]; split <;> simp
    map_smul' := by intro a x; funext p; simp only [Pi.smul_apply,RingHom.id_apply]; split <;> simp }

theorem left_apply (i : I) (x : Pair I) (p : Finset I × Finset I) :
    left i x p = if i ∈ p.1 then x (p.1.erase i,p.2) else 0 := rfl

theorem right_apply (i : I) (x : Pair I) (p : Finset I × Finset I) :
    right i x p = if i ∈ p.2 then x (p.1,p.2.erase i) else 0 := rfl

theorem left_left (i j : I) : Commute (left i) (left j) := by
  rw [Commute,SemiconjBy]
  ext x p : 2
  change cut i (cut j (fun s => x (s,p.2))) p.1 =
    cut j (cut i (fun s => x (s,p.2))) p.1
  rw [cut_comm]

theorem right_right (i j : I) : Commute (right i) (right j) := by
  rw [Commute,SemiconjBy]
  ext x p : 2
  change cut i (cut j (fun s => x (p.1,s))) p.2 =
    cut j (cut i (fun s => x (p.1,s))) p.2
  rw [cut_comm]

theorem left_right (i j : I) : Commute (left i) (right j) := by
  rw [Commute,SemiconjBy]
  ext x p : 2
  change left i (right j x) p = right j (left i x) p
  simp only [left_apply,right_apply]
  split_ifs <;> rfl

def first (d : I → ℂ) : Operator I := ∑ i, d i • left i
def second (d : I → ℂ) : Operator I := ∑ i, d i • right i

theorem first_apply (d : I → ℂ) (x : Pair I) (p : Finset I × Finset I) :
    first d x p = diff d (fun s => x (s,p.2)) p.1 := by
  simp only [first,sum_apply,smul_apply,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,diff_eq,cut,left_apply]

theorem second_apply (d : I → ℂ) (x : Pair I) (p : Finset I × Finset I) :
    second d x p = diff d (fun s => x (p.1,s)) p.2 := by
  simp only [second,sum_apply,smul_apply,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,diff_eq,cut,right_apply]

theorem first_pair (d : I → ℂ) (z u : Vec I) :
    first (fun i => conj (d i)) (pair z u) = pair (diff d z) u := by
  funext p
  simp only [first_apply,pair,diff,map_sum,map_mul,Finset.sum_mul,mul_assoc]

theorem second_pair (d : I → ℂ) (z u : Vec I) :
    second d (pair z u) = pair z (diff d u) := by
  funext p
  simp only [second_apply,pair,diff,Finset.mul_sum,mul_left_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Wick
end
