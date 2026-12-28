module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Contact.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Band

/-! Exact signed telescoping identity for the integrated point splitting.
The sum runs over the marked slot, color word and tensor mode. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Insertion.Contact

open QFTInfra.CFT Radial
open Critical.Interaction hiding radius

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B q t : ℝ} {z : Point 2}

variable {n : ℕ} {f : Fin n → SpinTest 2} {A : Point 2 → Tensor}
  {μ : FieldLaw 2} {K₀ : Kernel 2} {h : ℝ}

def removed (G : ScalarStressKernel 2 (Fin 2)) (Δ B : ℝ) (f : Fin n → SpinTest 2)
    (A : Point 2 → Tensor) (h : ℝ) (j : ℕ) : ℝ :=
  ∫ p : Point 2 × Config 2 n, (1 - centerMask n j (Fin.cons p.1 p.2)) * splitDensity G Δ B f A h p

theorem channel_sum (G : ScalarStressKernel 2 (Fin 2)) (Δ B h : ℝ) (j : ℕ)
    (f : Fin n → SpinTest 2) (A : Point 2 → Tensor) (p : Point 2 × Config 2 n) :
    ∑ i, ∑ l, ∑ a, channel G Δ B h j f A i l a p =
      (centerMask n (j+1) (Fin.cons p.1 p.2) - centerMask n j (Fin.cons p.1 p.2)) *
        splitDensity G Δ B f A h p := by
  have ht := legMask_sum j false (Fin.cons p.1 p.2)
  simp only [Bool.false_eq_true, ite_false] at ht
  rw [← ht, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [splitDensity, spinTestDensity, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [channel, splitStress_smul, ← Finset.mul_sum, ← Finset.sum_mul, split_component]
  rfl

theorem removed_integrable {F : Point 2 × Config 2 n → ℝ} (hi : Integrable F) (j : ℕ) :
    Integrable (fun p => (1 - centerMask n j (Fin.cons p.1 p.2)) * F p) := by
  have he := split_mul_integrable hi (centerMask_smooth n j).continuous (centerMask_mem_Icc _ _)
  simpa only [sub_mul, one_mul, Pi.sub_def] using! hi.sub he

theorem removed_sub (hm : RepresentsCompactMoments μ K₀) (hk : Conformal K₀ Δ)
    (hG : ∀ m (a : Fin m → Fin 2) (x : Config 2 m), Function.Injective x →
      G m (.inl ∘ a) x = K₀ m a x)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) (hh : 0 < h) (j : ℕ) :
    removed G Δ B f A h j - removed G Δ B f A h (j+1) =
      ∑ i, ∑ l, ∑ a, ∫ p, channel G Δ B h j f A i l a p := by
  have hi := splitDensity_integrable (B := B) hm hk hG hf hA hh
  let D := channel G Δ B h j f A
  have ha (i l a) (_ha : a ∈ Finset.univ) : Integrable (D i l a) :=
    channel_integrable hm hk hG hf hA hh j i l a
  have hl (i l) (_hl : l ∈ Finset.univ) : Integrable (fun p => ∑ a, D i l a p) :=
    integrable_finsetSum _ (ha i l)
  have hm' (i) (_hi : i ∈ Finset.univ) : Integrable (fun p => ∑ l, ∑ a, D i l a p) :=
    integrable_finsetSum _ (hl i)
  refine Eq.trans ?_ (show (∫ p, ∑ i, ∑ l, ∑ a, D i l a p) =
      ∑ i, ∑ l, ∑ a, ∫ p, D i l a p from ?_)
  · rw [removed, removed, ← integral_sub (removed_integrable hi j) (removed_integrable hi (j+1))]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only [D]
    rw [channel_sum]
    ring
  rw [integral_finsetSum _ hm']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (hl i)]
  exact Finset.sum_congr rfl fun l _ => integral_finsetSum _ (ha i l)

end Insertion.Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
