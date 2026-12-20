module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.Action

/-! Positive definiteness is applied once to the entire support of the
polynomial. Distinct orders and internal words retain their cross terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open scoped ComplexConjugate

variable {d n m : ℕ} {Label : Type*} {W : JointDistribution d Label}

def Hermitian (W : JointDistribution d Label) : Prop :=
  ∀ (n : ℕ) (l : Fin n → Label) (f g : Test d n),
    (∀ x, g x = starRingEnd ℂ (f (x ∘ Fin.rev))) →
    W n (l ∘ Fin.rev) g = starRingEnd ℂ (W n l f)

theorem Hermitian.reverse (hh : Hermitian W) (u : Word d Label) :
    moment W (reverseAdjoint u) = conj (moment W u) := by
  have h (n : ℕ) (l : Fin n → Label) (f : Fin n → Window d) :
      moment W (reverseAdjoint (make l f)) = conj (moment W (make l f)) := by
    rw [reverseAdjoint_make,moment_make,moment_make]
    exact hh n l _ _ (reverseTests_tensor f)
  simpa only [make_labels_tests] using h _ (labels u) (tests u)

theorem scaled_adjointTensor (c b : ℂ) (f : Fin n → Window d) (g : Fin m → Window d) :
    IsAdjointTensor (c • SchwartzMap.productTensor f) (b • SchwartzMap.productTensor g)
      ((conj c * b) • SchwartzMap.productTensor (Fin.append (reverseTests f) g)) := by
  intro x
  rw [smul_apply,smul_eq_mul,adjointTensor f g x,smul_apply,smul_apply,
    smul_eq_mul,smul_eq_mul,map_mul]
  ring

def pairing (W : JointDistribution d Label) (u v : Word d Label) :=
  moment W (reverseAdjoint u ++ v)

theorem pairing_conj (hh : Hermitian W) (u v : Word d Label) :
    conj (pairing W v u) = pairing W u v := by
  rw [pairing,pairing,← hh.reverse,reverseAdjoint_append,reverseAdjoint_reverseAdjoint]

theorem pairing_cons (W : JointDistribution d Label) (a : JointField.Letter d Label)
    (u v : Word d Label) : pairing W (a :: u) v = pairing W u (adjointLetter a :: v) := by
  rw [pairing,pairing,reverseAdjoint_cons,List.append_assoc,List.singleton_append]

theorem pairing_positive_finite (hp : JointPositiveDefinite W) (k : ℕ)
    (u : Fin k → Word d Label) (c : Fin k → ℂ) :
    0 ≤ (∑ i, ∑ j, conj (c i) * c j * pairing W (u i) (u j)).re := by
  have h := hp k (fun i => (u i).length) (fun i => labels (u i))
    (fun i => c i • SchwartzMap.productTensor (tests (u i)))
    (fun i j => (conj (c i) * c j) •
      SchwartzMap.productTensor (Fin.append (reverseTests (tests (u i))) (tests (u j))))
    (fun _ _ => scaled_adjointTensor _ _ _ _)
  simpa only [map_smul,smul_eq_mul,pairing,moment_pair] using h.2

theorem pairing_positive (hp : JointPositiveDefinite W) (f : Word d Label →₀ ℂ) :
    0 ≤ (gramForm (pairing W) f f).re := by
  classical
  let e := (Fintype.equivFin ↥f.support).symm
  let u (i : Fin (Fintype.card ↥f.support)) := (e i).val
  have he (g : Word d Label → ℂ) : ∑ i, g (u i) = ∑ w ∈ f.support, g w :=
    (Equiv.sum_comp e (fun z => g z.val)).trans (Finset.sum_coe_sort _ _)
  let B (v w : Word d Label) := conj (f v) * f w * pairing W v w
  have h := pairing_positive_finite hp _ u (f ∘ u)
  change 0 ≤ (∑ i, ∑ j, B (u i) (u j)).re at h
  simp_rw [he (B _)] at h
  rw [he (fun v => ∑ w ∈ f.support, B v w)] at h
  exact h

def wordGram (W : JointDistribution d Label) (hh : Hermitian W) (hp : JointPositiveDefinite W) :
    Gram (Word d Label) :=
  ⟨pairing W,pairing_conj hh,pairing_positive hp⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum
end
