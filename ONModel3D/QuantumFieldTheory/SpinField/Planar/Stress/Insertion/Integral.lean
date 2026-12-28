module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Bound

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical Critical.Interaction QFTInfra.Foundation QFTInfra.CFT
open Filter MeasureTheory
open scoped Topology ContDiff

/-! The point-splitting integrand is integrable for every positive width.
The proof uses only compact magnetic moments and similarity covariance. -/

variable {G : ScalarStressKernel 2 (Fin 2)} {μ : FieldLaw 2} {K : Kernel 2}
  {Δ B h : ℝ} {n : ℕ} {f : Fin n → SpinTest 2} {A : Point 2 → Tensor}

namespace Insertion

theorem continuous_weight (hA : IsWindow A) (k : Fin 3) (s : Bool) :
    Continuous fun x => weight (A x) k s := by
  have ht : Continuous fun x => (A x).trace :=
    continuous_finsetSum _ fun i _ => hA.continuous_entry i i
  exact ((ht.div_const 3).sub (hA.continuous_entry k k)).add
    (continuous_const.mul (hA.continuous_entry _ _))

theorem compact_weight (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A)
    (k : Fin 3) (s : Bool) (l : Fin n → Fin 2) :
    HasCompactSupport (fun p : Point 2 × Config 2 n =>
      weight (A p.1) k s * ∏ i, f i (p.2 i) (l i)) := by
  refine HasCompactSupport.of_support_subset_isCompact (testSupport_compact hf hA) ?_
  intro p hp
  change weight (A p.1) k s * (∏ i, f i (p.2 i) (l i)) ≠ 0 at hp
  constructor
  · by_contra hx
    rw [image_eq_zero_of_notMem_tsupport hx, weight_zero, zero_mul] at hp
    exact hp rfl
  · intro i
    by_contra hx
    have hz : f i (p.2 i) (l i) = 0 := by rw [image_eq_zero_of_notMem_tsupport hx]; rfl
    exact hp (mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) hz))

theorem pair_integrable
    (hm : RepresentsCompactMoments μ K) (hk : Conformal K Δ)
    (hG : ∀ m (a : Fin m → Fin 2) (x : Config 2 m), Function.Injective x →
      G m (.inl ∘ a) x = K m a x)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) (hh : 0 < h)
    (k : Fin 3) (s : Bool) (l : Fin n → Fin 2) (i : Fin 2) :
    Integrable (fun p : Point 2 × Config 2 n =>
      weight (A p.1) k s *
        (G (n+2) (Fin.cons (.inl i) (Fin.cons (.inl i) (.inl ∘ l)))
          (pairConfig (h • faceDirection k s) p) * ∏ j, f j (p.2 j) (l j))) := by
  let a := (Fin.cons i (Fin.cons i l) : Fin (n + 2) → Fin 2)
  have hu := smul_ne_zero hh.ne' (faceDirection_ne_zero k s)
  have hi := (local_pair hk a (magnetic_locallyIntegrable hm a) hu).congr
    (pair_ae_eq hG a hu).symm
  have hc : Continuous fun p : Point 2 × Config 2 n =>
      weight (A p.1) k s * ∏ j, f j (p.2 j) (l j) :=
    ((continuous_weight hA k s).comp continuous_fst).mul (by fun_prop)
  refine (hi.integrable_smul_left_of_hasCompactSupport hc (compact_weight hf hA k s l)).congr ?_
  exact Eventually.of_forall fun p => by
    simp only [Function.comp_apply, smul_eq_mul, a, Fin.comp_cons]
    ring

end Insertion

/-- No hypotheses on collisions of the magnetic windows or on the values of
the mixed kernel at collisions are needed. -/
theorem splitDensity_integrable
    (hm : RepresentsCompactMoments μ K) (hk : Conformal K Δ)
    (hG : ∀ m (a : Fin m → Fin 2) (x : Config 2 m), Function.Injective x →
      G m (.inl ∘ a) x = K m a x)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) (hh : 0 < h) :
    Integrable (splitDensity G Δ B f A h) := by
  unfold splitDensity spinTestDensity splitStress
  apply integrable_finsetSum
  intro l _
  simp only [mul_assoc, Finset.sum_mul]
  apply Integrable.const_mul
  apply Integrable.const_mul
  apply integrable_finsetSum
  intro k _
  apply integrable_finsetSum
  intro s _
  simp only [Finset.mul_sum]
  exact integrable_finsetSum _ fun i _ => Insertion.pair_integrable hm hk hG hf hA hh k s l i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
