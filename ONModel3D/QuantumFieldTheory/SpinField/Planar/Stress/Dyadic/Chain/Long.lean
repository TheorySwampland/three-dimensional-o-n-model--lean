module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Bound

/-!
# Diameter cutoff error

The mixed derivatives on tuples containing a long edge are summed in
absolute value with precisely the same factorial normalization.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

open scoped Classical

variable {α : Type} [Fintype α] (T : Grid.Table α) (ν : Grid.Law)
    (y : α × Fin 2 → ℝ) (M : ℝ)

def longCost (n : ℕ) : ℝ :=
  (n.factorial : ℝ)⁻¹ * ∑ i : Fin n → α,
    if Function.Injective i ∧ ¬close T M n i then
      ∑ b, |Posterior.mixed ν T.signal T.velocity y n i b|
    else 0

theorem omitted_bound (J : Jet) (I : Flux) (n : ℕ) {C : ℝ}
    (hc : ∀ i : Fin n → α, Function.Injective i → ¬close T M n i →
      ∀ b, |coefficient J I n (T.pos ∘ i) b| ≤ C) :
    |omitted T ν y M J I n| ≤ C * longCost T ν y M n := by
  rw [omitted, longCost, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n.factorial : ℝ)⁻¹),
    mul_left_comm C, Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : Function.Injective i ∧ ¬close T M n i
  · rw [ite_eq_left h, ite_eq_left h, atTuple, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun b _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hc i h.1 h.2 b) (abs_nonneg _)
  · simp [h]

theorem defect_bound (J : Jet) (I : Flux) {C : ℝ}
    (hc : ∀ n, 2 ≤ n → n ≤ 3 → ∀ i : Fin n → α, Function.Injective i → ¬close T M n i →
      ∀ b, |coefficient J I n (T.pos ∘ i) b| ≤ C) :
    |defect T ν y M J I| ≤ C * (longCost T ν y M 2 + longCost T ν y M 3) := by
  rw [defect, mul_add]
  exact (abs_add_le _ _).trans (add_le_add
    (omitted_bound T ν y M J I 2 (hc 2 le_rfl (by decide)))
    (omitted_bound T ν y M J I 3 (hc 3 (by decide) le_rfl)))

theorem affine_defect_bound (c : Part) {L : ℝ} (hL : 1 ≤ L) (hpos : ∀ i, ‖T.pos i‖ ≤ L) :
    |defect T ν y M (affineJet (polarization c)) (affineFlux (polarization c))| ≤
      (4096 * L ^ 3) * (longCost T ν y M 2 + longCost T ν y M 3) := by
  refine defect_bound T ν y M _ _ fun n _ _ i _ _ b => ?_
  rw [coefficient_affine]
  exact weight_bound n c hL (fun j => hpos (i j)) b

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
