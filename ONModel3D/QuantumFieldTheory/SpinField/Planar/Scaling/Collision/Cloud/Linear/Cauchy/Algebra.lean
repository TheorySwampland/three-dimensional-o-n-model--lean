module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Linear.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Linear.Cauchy.Pair

/-! Real bilinearity of the reflected Gram form and linearity of a
physical reading in the signed vector variable. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open NonGaussian
open Replica.Free (Dose Legs)

variable (ν : State) (z : UnitFn) (n : ℕ) (i : Fin 3) (k : ℤ)

theorem inner_add_left (U V W : Vector) :
    inner ν z n i k (U + V) W = inner ν z n i k U W + inner ν z n i k V W :=
  sum_add U V _

theorem inner_add_right (U V W : Vector) :
    inner ν z n i k U (V + W) = inner ν z n i k U V + inner ν z n i k U W := by
  simp only [inner, sum_add, sum_add_fun]

theorem inner_sub_left (U V W : Vector) :
    inner ν z n i k (U - V) W = inner ν z n i k U W - inner ν z n i k V W :=
  sum_sub U V _

theorem inner_sub_right (U V W : Vector) :
    inner ν z n i k U (V - W) = inner ν z n i k U V - inner ν z n i k U W := by
  simp only [inner, sum_sub, sum_sub_fun]

theorem inner_smul_left (c : ℝ) (U V : Vector) :
    inner ν z n i k (c • U) V = c * inner ν z n i k U V :=
  sum_smul c U _

theorem inner_smul_right (c : ℝ) (U V : Vector) :
    inner ν z n i k U (c • V) = c * inner ν z n i k U V := by
  simp only [inner, sum_smul, sum_const_mul]

theorem inner_neg_left (U V : Vector) :
    inner ν z n i k (-U) V = -inner ν z n i k U V :=
  sum_neg U _

theorem inner_neg_right (U V : Vector) :
    inner ν z n i k U (-V) = -inner ν z n i k U V := by
  simpa only [neg_one_smul, neg_one_mul] using inner_smul_right ν z n i k (-1) U V

@[simp] theorem inner_zero_left (U : Vector) : inner ν z n i k 0 U = 0 :=
  sum_zero _

@[simp] theorem inner_zero_right (U : Vector) : inner ν z n i k U 0 = 0 := by
  simp [inner, sum]

theorem inner_sub_self {ν : State} (hν : IsFreeBoundaryState betaChi ν)
    (z : UnitFn) (n : ℕ) (i : Fin 3) (k : ℤ) (U V : Vector) :
    inner ν z n i k (U - V) (U - V) =
      inner ν z n i k U U - 2 * inner ν z n i k U V + inner ν z n i k V V := by
  rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_comm hν z n i k V U]
  ring

variable {K : Type} (f : K → Dose) (s : Finset K) (P N : Legs)

theorem test_add (U V : Vector) :
    test ν z n f s P N (U + V) = test ν z n f s P N U + test ν z n f s P N V :=
  sum_add U V _

theorem test_sub (U V : Vector) :
    test ν z n f s P N (U - V) = test ν z n f s P N U - test ν z n f s P N V :=
  sum_sub U V _

theorem test_smul (c : ℝ) (U : Vector) :
    test ν z n f s P N (c • U) = c * test ν z n f s P N U :=
  sum_smul c U _

theorem test_neg (U : Vector) :
    test ν z n f s P N (-U) = -test ν z n f s P N U :=
  sum_neg U _

@[simp] theorem test_zero : test ν z n f s P N 0 = 0 := sum_zero _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
