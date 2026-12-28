module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Average

/-!
# Vertical tilt after prescribing the first coordinate

Every nonnegative exponential source in the vertical coordinate has
conditional mean at least its value under the horizontally aligned
boundary. The same transverse sign can be used at several observed sites.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored

open Critical.AxialComparison MeasureTheory

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {S T : Finset V} (x y : E → V) {J : E → ℝ} {q : V → V}
    {a b : V → ℝ} {t : ℝ}

theorem total_compare (hJ : 0 ≤ J) (hq : ∀ i ∈ S, q i ∈ S) (hd : Disjoint S T)
    (ha : ∀ i, |a i| ≤ 1) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    total x y J S T q a b 0 * total x y J S T q 1 0 t ≤
      total x y J S T q 1 0 0 * total x y J S T q a b t := by
  have h := compare_partitions amplitudePrior
    (powers x y (horizontal S)) (powers x y (vertical S q))
    (edges_ferromagnetic S x y hJ (zero_le_one : (0 : V → ℝ) ≤ 1))
    (edges_ferromagnetic S x y hJ le_rfl) (edges_dominated S x y hJ ha)
    (edges_increased S x y hJ hb) (source_increasing E T ht)
  have h0 : source E T 0 = 0 := by
    funext u d
    cases d <;> simp [source]
  apply le_of_mul_le_mul_left _ (mul_pos (signCount_pos V) (signCount_pos V))
  rw [mul_mul_mul_comm, mul_mul_mul_comm (signCount V) (signCount V)]
  simp only [total_eq x y J hq hd, h0, add_zero]
  rw [mul_mul_mul_comm, mul_mul_mul_comm (Fintype.card (V → Bool) : ℝ) _ _
    (∫ u, jointWeight (powers x y (horizontal S)) (powers x y (vertical S q))
       (edges S x y J a) (edges S x y J b + source E T t) u ∂Measure.pi fun _ => amplitudePrior)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored
end
