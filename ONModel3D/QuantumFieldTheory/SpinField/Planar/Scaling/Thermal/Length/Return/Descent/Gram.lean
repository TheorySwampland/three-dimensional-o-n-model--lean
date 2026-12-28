module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Descent.Reflect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Mirror.Cauchy

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Active

open Collision Collision.Replica Collision.Replica.Reflect Collision.Ring
open Replica.Free (Dose Legs form_test mirrorDose_zero)

variable {ν : State} {J : Type} {i : Fin 3} {k : ℤ} {above : Bool}

theorem form_gram (hν : Active ν) (z : UnitFn) (n : ℕ)
    (i : Fin 3) (k : ℤ) (U V P N : Legs) :
    form ν i k (innerTest z n i k U V) (innerTest z n i k P N) =
      gram ν z n i k U V P N := by
  unfold innerTest
  rw [form_smul_left, form_smul_right, form_conj, form_mirror, form_symm hν,
    form_test, mirrorDose_zero, zero_add, gram, ← mul_assoc, ← pow_add]

theorem form_gram_sum (hν : Active ν) (z : UnitFn) (n : ℕ)
    (i : Fin 3) (k : ℤ) (a : Finset J) (c : J → ℝ) (U V : J → Legs) :
    let H := fun w => ∑ j ∈ a, c j • innerTest z n i k (U j) (V j) w
    form ν i k H H = ∑ j ∈ a, ∑ l ∈ a, c j * c l * gram ν z n i k (U j) (V j) (U l) (V l) := by
  dsimp only
  rw [form_sum_smul_self ν i k a c _ (fun j _ => continuous_innerTest z n i k (U j) (V j))]
  simp only [form_gram hν]

theorem gram_sum_nonneg (hν : Active ν) (z : UnitFn) (n : ℕ)
    (a : Finset J) (c : J → ℝ) (U V : J → Legs)
    (hi : ∀ j ∈ a, inside (side i k (!above)) (U j) (V j)) :
    0 ≤ ∑ j ∈ a, ∑ l ∈ a, c j * c l * gram ν z n i k (U j) (V j) (U l) (V l) := by
  have hl := Local.sum a _ fun j hj => (innerTest_local z n (hi j hj)).smul (c j)
  rw [← form_gram_sum hν z n i k a c U V]
  cases above
  · exact form_nonneg_below hν hl
  · exact form_nonneg hν hl


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Active
