module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Error

/-! The omitted long tuples are estimated under the actual product law.
The number of axis choices is six for each report in a tuple. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Posterior
open scoped Classical

variable {I : Type} [Fintype I] {ν : Grid.Law} {T : Grid.Table I} {M E : ℝ} {n : ℕ}

private theorem sum_estimate {α Ω : Type} [Fintype α] [MeasurableSpace Ω] {Q : Measure Ω}
    {f : α → Ω → ℝ} (hi : ∀ i, Integrable (f i) Q)
    (hb : ∀ i, (∫ p, f i p ∂Q) ≤ E) :
    Integrable (fun p => ∑ i, f i p) Q ∧
      (∫ p, ∑ i, f i p ∂Q) ≤ Fintype.card α * E := by
  refine ⟨integrable_finsetSum _ fun i _ => hi i, ?_⟩
  rw [integral_finsetSum _ fun i _ => hi i]
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => hb i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The bound concerns only injective tuples with a long edge. -/
def LongBound (T : Grid.Table I) (ν : Grid.Law) (M : ℝ) (n : ℕ) (E : ℝ) : Prop :=
  ∀ i : Fin n → I, Function.Injective i → ¬close T M n i → ∀ b,
    let f := fun p : SpinConfiguration 2 × (I × Fin 2 → ℝ) =>
      mixed ν T.signal T.velocity (Grid.report T p.1 p.2) n i b
    Integrable f (ν.toMeasure.prod (Grid.noise I)) ∧
      (∫ p, |f p| ∂ν.toMeasure.prod (Grid.noise I)) ≤ E

/-- Keep the factorial used in the chain. -/
def tupleCount (I : Type) [Fintype I] (n : ℕ) : ℝ :=
  (n.factorial : ℝ)⁻¹ * ((Fintype.card I : ℝ) ^ n * 6 ^ n)

theorem LongBound.integral (h : LongBound T ν M n E) (hE : 0 ≤ E) :
    let f := fun p : SpinConfiguration 2 × (I × Fin 2 → ℝ) =>
      longCost T ν (Grid.report T p.1 p.2) M n
    Integrable f (ν.toMeasure.prod (Grid.noise I)) ∧
      (∫ p, f p ∂ν.toMeasure.prod (Grid.noise I)) ≤ tupleCount I n * E := by
  let Q := ν.toMeasure.prod (Grid.noise I)
  let g := fun (i : Fin n → I) (p : SpinConfiguration 2 × (I × Fin 2 → ℝ)) =>
    if Function.Injective i ∧ ¬close T M n i then
      ∑ b, |mixed ν T.signal T.velocity (Grid.report T p.1 p.2) n i b|
    else (0 : ℝ)
  have ht (i : Fin n → I) : Integrable (g i) Q ∧ (∫ p, g i p ∂Q) ≤ 6 ^ n * E := by
    by_cases hi : Function.Injective i ∧ ¬close T M n i
    · have hb := h i hi.1 hi.2
      let f := fun (b : Fin n → Axis) (p : SpinConfiguration 2 × (I × Fin 2 → ℝ)) =>
        |mixed ν T.signal T.velocity (Grid.report T p.1 p.2) n i b|
      have hu := sum_estimate (f := f) (Q := Q) (fun b => (hb b).1.abs) (fun b => (hb b).2)
      have he : Fintype.card Axis = 6 := by simp [Axis]
      simpa only [g, ite_eq_left hi, f, Fintype.card_fun, Fintype.card_fin, he, Nat.cast_pow,
        Nat.cast_ofNat] using hu
    · simp only [g, ite_eq_right hi, integral_zero]
      exact ⟨integrable_const _, by positivity⟩
  obtain ⟨hi, hb⟩ := sum_estimate (f := g) (Q := Q) (fun i => (ht i).1) (fun i => (ht i).2)
  dsimp only
  refine ⟨hi.const_mul _, ?_⟩
  simp only [longCost, integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (n.factorial : ℝ)⁻¹)).trans_eq ?_
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, tupleCount, mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
