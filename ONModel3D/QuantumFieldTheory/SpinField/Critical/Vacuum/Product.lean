module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.Positive

/-! Two equivalent ways to state positivity on finite polynomials of smeared fields.
The coefficients are independent of the tests, including for empty words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open scoped ComplexConjugate

variable {d n m : ℕ} {Label : Type*} {W : JointDistribution d Label}

def ProductPositive (W : JointDistribution d Label) : Prop :=
  ∀ (k : ℕ) (n : Fin k → ℕ) (l : (i : Fin k) → Fin (n i) → Label)
    (f : (i : Fin k) → Fin (n i) → Window d) (c : Fin k → ℂ),
    let q := ∑ i, ∑ j, conj (c i) * c j *
      W (n i + n j) (Fin.append (l i ∘ Fin.rev) (l j))
        (SchwartzMap.productTensor (Fin.append (reverseTests (f i)) (f j)))
    q.im = 0 ∧ 0 ≤ q.re

def WordPositive (W : JointDistribution d Label) : Prop :=
  ∀ (k : ℕ) (u : Fin k → Word d Label) (c : Fin k → ℂ),
    let q := ∑ i, ∑ j, conj (c i) * c j * pairing W (u i) (u j)
    q.im = 0 ∧ 0 ≤ q.re

theorem ProductPositive.of_joint (hp : JointPositiveDefinite W) : ProductPositive W := by
  intro k n l f c
  have h := hp k n l (fun i => c i • SchwartzMap.productTensor (f i))
    (fun i j => (conj (c i) * c j) •
      SchwartzMap.productTensor (Fin.append (reverseTests (f i)) (f j)))
    (fun _ _ => scaled_adjointTensor _ _ _ _)
  simpa only [map_smul,smul_eq_mul] using h

theorem ProductPositive.words (hp : ProductPositive W) : WordPositive W := by
  intro k u c
  simpa only [pairing,moment_pair] using
    hp k (fun i => (u i).length) (fun i => labels (u i)) (fun i => tests (u i)) c

theorem WordPositive.products (hp : WordPositive W) : ProductPositive W := by
  intro k n l f c
  simpa only [pairing,reverseAdjoint_make,make_append,moment_make] using
    hp k (fun i => make (l i) (f i)) c

/-- Reindex a single polynomial, simultaneously in its two arguments. -/
theorem WordPositive.finite (hp : WordPositive W) {ι : Type*} [Fintype ι]
    (u : ι → Word d Label) (c : ι → ℂ) :
    let q := ∑ i, ∑ j, conj (c i) * c j * pairing W (u i) (u j)
    q.im = 0 ∧ 0 ≤ q.re := by
  let e := (Fintype.equivFin ι).symm
  let B (i j : ι) := conj (c i) * c j * pairing W (u i) (u j)
  have he : (∑ i, ∑ j, B (e i) (e j)) = ∑ i, ∑ j, B i j := by
    simp_rw [Equiv.sum_comp e (B _)]
    exact Equiv.sum_comp e (fun i => ∑ j, B i j)
  change (∑ i, ∑ j, B i j).im = 0 ∧ 0 ≤ (∑ i, ∑ j, B i j).re
  rw [← he]
  exact hp _ (u ∘ e) (c ∘ e)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum
end
