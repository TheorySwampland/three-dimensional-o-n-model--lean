module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Error

/-!
# The full mixed reading as a sum over ordered tuples

Injectivity is automatic for nonzero coefficients. This fact also
allows a reduction from all labels to tuples of bounded diameter.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

open MeasureTheory

variable {α Ω : Type*} [Fintype α] [MeasurableSpace Ω]

theorem tuple_two (f : (Fin 2 → α) → ℝ) :
    (∑ i, f i) = ∑ i, ∑ j, f ![i, j] := by
  rw [← Equiv.sum_comp (finTwoArrowEquiv α).symm f, Fintype.sum_prod_type]
  rfl

theorem tuple_three (f : (Fin 3 → α) → ℝ) :
    (∑ i, f i) = ∑ i, ∑ j, ∑ k, f ![i, j, k] := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin 3 => α)) f, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tuple_two]
  rfl

theorem coefficient_distinct (J : Jet) {H : Potential} (hH : ∀ x y, H y x = -H x y)
    {n : ℕ} (x : Fin n → Point 2) (b : Fin n → Label) (h : ¬Function.Injective x) :
    coefficient J (edgeFlux H) n x b = 0 := by
  by_cases h₂ : n = 2
  · subst n
    have he : x 0 = x 1 := by
      by_contra hn
      apply h
      intro i j
      fin_cases i <;> fin_cases j <;> simp [hn, Ne.symm hn]
    simp [coefficient, two, he]
  by_cases h₃ : n = 3
  · subst n
    have he : x 0 = x 1 ∨ x 1 = x 2 ∨ x 0 = x 2 := by
      by_contra! hn
      apply h
      rintro i j
      fin_cases i <;> fin_cases j <;>
        simp [hn.1, hn.2.1, hn.2.2, Ne.symm hn.1, Ne.symm hn.2.1, Ne.symm hn.2.2]
    rw [coefficient, three_primitive]
    rcases he with he | he | he
    · rw [he, edgeChain_diag J hH, sub_self, add_zero]
    · rw [he, edgeChain_diag J hH, sub_add_cancel]
    · rw [he, edgeChain_diag J hH, edge_reverse J hH (x 2) (x 1)]
      ring
  exact coefficient_zero h₂ h₃ _ _ _ _

variable (x : α → Point 2) (ν : ProbabilityMeasure Ω) (S : α × Fin 2 → Ω → ℝ)
    (V : α → Label → Fin 2 → Ω → ℝ) (y : α × Fin 2 → ℝ)

def atTuple (J : Jet) (I : Flux) (n : ℕ) (i : Fin n → α) : ℝ :=
  ∑ b, coefficient J I n (x ∘ i) b * Posterior.mixed ν S V y n i b

def total (J : Jet) (I : Flux) (n : ℕ) : ℝ :=
  (n.factorial : ℝ)⁻¹ * ∑ i, atTuple x ν S V y J I n i

theorem tuple_distinct (J : Jet) {H : Potential} (hH : ∀ u v, H v u = -H u v)
    {n : ℕ} (i : Fin n → α) (hi : ¬Function.Injective i) :
    atTuple x ν S V y J (edgeFlux H) n i = 0 := by
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [coefficient_distinct J hH _ _ (fun h => hi (h.of_comp)), zero_mul]

theorem total_two (J : Jet) (I : Flux) :
    total x ν S V y J I 2 = (Table.ofPosterior x ν S V y).pairSum J := by
  rw [total, tuple_two, Table.pairSum, inv_mul_eq_div]
  rw [show ((2 : ℕ).factorial : ℝ) = 2 by norm_num [Nat.factorial]]
  refine congrArg (fun u : ℝ => u / 2) ?_
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [atTuple, tuple_two]
  rfl

theorem total_three (J : Jet) (I : Flux) :
    total x ν S V y J I 3 = (Table.ofPosterior x ν S V y).tripleSum J I := by
  rw [total, tuple_three, Table.tripleSum, inv_mul_eq_div]
  rw [show ((3 : ℕ).factorial : ℝ) = 6 by norm_num [Nat.factorial]]
  refine congrArg (fun u : ℝ => u / 6) ?_
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  rw [atTuple, tuple_three]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
