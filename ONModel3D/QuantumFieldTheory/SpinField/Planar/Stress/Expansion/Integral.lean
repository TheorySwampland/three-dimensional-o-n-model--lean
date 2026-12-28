module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Expansion.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Unique
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Integral

/-!
# Continuum integral of the split magnetic density

The tensor basis and the mask stay at the original center. Only the kernel
uses the displaced magnetic pair. This matches the order of the finite sums
in `splitLattice_eq_sum`.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid

open Critical MeasureTheory QFTInfra.Foundation

open Critical.Interaction hiding radius
open Insertion (pairConfig pair sum_pair)

variable {n : ℕ} {K : Kernel 2} {Δ : ℝ} {μ : FieldLaw 2} {f : Fin n → SpinTest 2}
    {A : Point 2 → Tensor} {m : Config 2 (n+1) → ℝ}

/-- One displaced magnetic word with its tensor test and position mask. -/
def splitTerm (K : Kernel 2) (t : Spacing) (f : Fin n → SpinTest 2)
    (A : Point 2 → Tensor) (m : Config 2 (n+1) → ℝ) (l : Fin n → Fin 2)
    (b : Fin 3 × Fin 3) (j : Fin 3) (s : Bool) (i : Fin 2) (y : Config 2 (n+1)) : ℝ :=
  testWeight f A m l b y *
    K (n+2) (Fin.cons i (Fin.cons i l))
      (pairConfig ((Real.sqrt 2 * t.val) • faceDirection j s) (y 0, Fin.tail y))

theorem integrable_splitTerm (t : Spacing) (hMom : RepresentsCompactMoments μ K)
    (hk : Conformal K Δ) (hf : ∀ i, HasCompactSupport ⇑(f i))
    (hA : IsWindow A) (hm : Continuous m)
    (l : Fin n → Fin 2) (b : Fin 3 × Fin 3) (j : Fin 3) (s : Bool) (i : Fin 2) :
    Integrable (splitTerm K t f A m l b j s i) := by
  let L : Fin (n+2) → Fin 2 := Fin.cons i (Fin.cons i l)
  have ht : 0 < t.val := t.property
  have hu : (Real.sqrt 2 * t.val) • faceDirection j s ≠ 0 :=
    smul_ne_zero (by positivity) (faceDirection_ne_zero _ _)
  have hk' := Insertion.local_pair hk L (Insertion.magnetic_locallyIntegrable hMom L) hu
  let w := fun p : Point 2 × Config 2 n => testWeight f A m l b (Fin.cons p.1 p.2)
  have hc : Continuous w := (continuous_testWeight hA hm f l b).comp (Insertion.continuous_cons n)
  have hs : HasCompactSupport w := by
    refine HasCompactSupport.of_support_subset_isCompact (Insertion.testSupport_compact hf hA) ?_
    intro p hp
    obtain ⟨q, hq, he⟩ := testWeight_support hf hA m l b
      (subset_tsupport _ (show Fin.cons p.1 p.2 ∈ Function.support (testWeight f A m l b) from hp))
    have hqp : q = p := (Fin.consEquiv (fun _ : Fin (n+1) => Point 2)).injective he
    exact hqp ▸ hq
  have h := hk'.integrable_smul_left_of_hasCompactSupport hc hs
  have hv := (volume_preserving_piFinSuccAbove (n := n) (fun _ => Point 2) 0).symm
  apply (hv.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mp
  simpa only [Function.comp_def, splitTerm, MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_zero', Fin.cons_zero, Fin.tail_cons,
    w, smul_eq_mul, L] using! h

private theorem pair_expansion (U : Tensor) (hU : U.IsSymm) (M : Fin 3 → Bool → ℝ) :
    (∑ j, ∑ s, weight U j s * M j s) =
      ∑ b : Fin 3 × Fin 3, U b.1 b.2 / 2 * ∑ j, ∑ s, weight (pair b) j s * M j s := by
  let L : Tensor →ₗ[ℝ] ℝ := {
    toFun X := ∑ j, ∑ s, weight X j s * M j s
    map_add' _ _ := by simp only [weight_add, add_mul, Finset.sum_add_distrib]
    map_smul' _ _ := by simp only [weight_smul, mul_assoc, ← Finset.mul_sum, smul_eq_mul, RingHom.id_apply]
  }
  have he := congrArg L (sum_pair U hU)
  simp only [map_sum, map_smul, smul_eq_mul] at he
  exact he.symm

theorem magneticSplitDensity_eq_sum (K : Kernel 2) (Δ B : ℝ) (t : Spacing)
    (f : Fin n → SpinTest 2) (hA : IsWindow A) (m : Config 2 (n+1) → ℝ)
    (p : Point 2 × Config 2 n) :
    m (Fin.cons p.1 p.2) * magneticSplitDensity K Δ B f A (Real.sqrt 2 * t.val) p =
      ∑ l, ∑ b, (-(3 * Δ) / (8 * Real.pi * B)) *
        ((2 * (Real.sqrt 2 * t.val)) ^ (2 * Δ - 3) / 2) *
          ∑ j, ∑ s, weight (pair b) j s *
            ∑ i, splitTerm K t f A m l b j s i (Fin.cons p.1 p.2) := by
  unfold magneticSplitDensity spinTestDensity
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  dsimp only
  rw [pair_expansion _ (hA.2.1 p.1), Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [splitTerm, testWeight, Fin.cons_zero, Fin.tail_cons, Fin.cons_succ, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Reconstruct the integral from the individual displaced terms. Only
integrability is used to move the finite sums outside the integral. -/
theorem splitIntegral_eq_sum_of_integrable (B : ℝ) (t : Spacing) (hA : IsWindow A)
    (hi : ∀ l b j s i, Integrable (splitTerm K t f A m l b j s i)) :
    (∫ p : Point 2 × Config 2 n, m (Fin.cons p.1 p.2) *
      magneticSplitDensity K Δ B f A (Real.sqrt 2 * t.val) p) =
    ∑ l, ∑ b, (-(3 * Δ) / (8 * Real.pi * B)) *
      ((2 * (Real.sqrt 2 * t.val)) ^ (2 * Δ - 3) / 2) *
        ∑ j : Fin 3, ∑ s : Bool, weight (pair b) j s *
          ∑ i : Fin 2, ∫ y : Config 2 (n+1), testWeight f A m l b y *
            K (n+2) (Fin.cons i (Fin.cons i l))
              (pairConfig ((Real.sqrt 2 * t.val) • faceDirection j s) (y 0, Fin.tail y)) := by
  let C := (-(3 * Δ) / (8 * Real.pi * B)) * ((2 * (Real.sqrt 2 * t.val)) ^ (2 * Δ - 3) / 2)
  let V := fun l b j s (y : Config 2 (n+1)) =>
    weight (pair b) j s * ∑ i, splitTerm K t f A m l b j s i y
  let F := fun l b (y : Config 2 (n+1)) => C * ∑ j, ∑ s, V l b j s y
  have hv (l b j s) : Integrable (V l b j s) :=
    (integrable_finsetSum _ fun i _ => hi l b j s i).const_mul _
  have hj (l b j) : Integrable (fun y => ∑ s, V l b j s y) :=
    integrable_finsetSum _ fun s _ => hv l b j s
  have hF (l b) : Integrable (F l b) :=
    (integrable_finsetSum _ fun j _ => hj l b j).const_mul _
  let H (y : Config 2 (n+1)) := ∑ l, ∑ b, F l b y
  refine Eq.trans ?_ ((integral_cons H).trans ?_)
  · exact integral_congr_ae (.of_forall (magneticSplitDensity_eq_sum K Δ B t f hA m))
  unfold H
  rw [integral_finsetSum _ (fun l _ => integrable_finsetSum _ fun b _ => hF l b)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_finsetSum _ (fun b _ => hF l b)]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold F
  rw [integral_const_mul, integral_finsetSum _ (fun j _ => hj l b j)]
  refine congrArg (C * ·) (Finset.sum_congr rfl fun j _ => ?_)
  rw [integral_finsetSum _ (fun s _ => hv l b j s)]
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold V
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi l b j s i)]
  rfl

/-- At every positive width, compact magnetic moments and conformal covariance
give all the integrability needed here, including at overlapping windows. -/
theorem splitIntegral_eq_sum (B : ℝ) (t : Spacing) (hMom : RepresentsCompactMoments μ K)
    (hk : Conformal K Δ) (hf : ∀ i, HasCompactSupport ⇑(f i))
    (hA : IsWindow A) (hm : Continuous m) :
    (∫ p : Point 2 × Config 2 n, m (Fin.cons p.1 p.2) *
      magneticSplitDensity K Δ B f A (Real.sqrt 2 * t.val) p) =
    ∑ l, ∑ b, (-(3 * Δ) / (8 * Real.pi * B)) *
      ((2 * (Real.sqrt 2 * t.val)) ^ (2 * Δ - 3) / 2) *
        ∑ j : Fin 3, ∑ s : Bool, weight (pair b) j s *
          ∑ i : Fin 2, ∫ y : Config 2 (n+1), testWeight f A m l b y *
            K (n+2) (Fin.cons i (Fin.cons i l))
              (pairConfig ((Real.sqrt 2 * t.val) • faceDirection j s) (y 0, Fin.tail y)) :=
  splitIntegral_eq_sum_of_integrable B t hA (integrable_splitTerm t hMom hk hf hA hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid
end
