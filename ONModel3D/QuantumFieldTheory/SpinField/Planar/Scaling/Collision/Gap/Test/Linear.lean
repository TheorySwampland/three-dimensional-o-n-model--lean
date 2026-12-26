module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.Definition

/-! The signed test commutes with a common finite insertion. The
insertion site is shared by both replicas in every summand. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap

open Replica.Free (Dose Legs)
open Cloud (sum sum_add_fun sum_const_mul)
open Collision.Ring (Zone)
open NonGaussian.Harmonic.Spatial (point)

variable (X V Y : Dose)

theorem test_add (F G : Legs → Legs → ℝ) :
    test X V Y (fun P N => F P N + G P N) = test X V Y F + test X V Y G := by
  simp only [test, terms, mul_add, Finset.sum_add_distrib, sum_add_fun]

theorem test_const_mul (t : ℝ) (F : Legs → Legs → ℝ) :
    test X V Y (fun P N => t * F P N) = t * test X V Y F := by
  simp only [test, terms, mul_left_comm _ t, ← Finset.mul_sum, sum_const_mul]

theorem test_linear (F G : Legs → Legs → ℝ) (t : ℝ) :
    test X V Y (fun P N => F P N + t * G P N) = test X V Y F + t * test X V Y G := by
  rw [test_add X V Y F (fun P N => t * G P N), test_const_mul]

theorem test_finsetSum {J : Type*} (s : Finset J) (F : J → Legs → Legs → ℝ) :
    test X V Y (fun P N => ∑ j ∈ s, F j P N) = ∑ j ∈ s, test X V Y (F j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [test, terms, sum]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [test_add X V Y (F a) (fun P N => ∑ j ∈ s, F j P N), ih]

theorem test_sum (D : Zone) (n : ℕ) (F : Legs → Legs → Site → ℝ) :
    test X V Y (fun P N => D.sum n (F P N)) =
      D.sum n (fun i => test X V Y (fun P N => F P N i)) := by
  simp only [Zone.sum, Ring.avg, div_eq_inv_mul]
  rw [test_const_mul, test_finsetSum X V Y _ (fun i P N => D.shape (point n i) * F P N i)]
  simp only [test_const_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap
