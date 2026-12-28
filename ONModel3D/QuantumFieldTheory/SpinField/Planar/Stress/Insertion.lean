module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Masked

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical Critical.Interaction QFTInfra.Foundation QFTInfra.CFT
open Filter MeasureTheory
open scoped Topology ContDiff

/-! A canonical contact insertion, with pointwise splitting used at separated
points and the integral of the split density used at coincidences. -/

/-- Once the overlapping integrals converge, local boundedness of the split
correlations for fixed polarizations suffices for all separated readings.
Tracelessness holds directly at every width. -/
theorem HasInsertionLimit.insertion {G : ScalarStressKernel 2 (Fin 2)} {Δ B : ℝ}
    (h : HasInsertionLimit G Δ B) (hs : HasPointSplitting G Δ B) (hb : HasSplitBound G Δ B) :
    IsStressInsertion G Δ B (splitInsertion G Δ B) where
  limit _ _ hf _ hA := h.limit hf hA
  separated _ _ hf _ hA hd := h.separated hs hb hf hA hd
  traceless _ f _ g _ := splitInsertion_traceless G Δ B f g

variable {G : ScalarStressKernel 2 (Fin 2)} {μ : FieldLaw 2} {K : Kernel 2} {Δ B : ℝ}

/-- At each magnetic order and for each test word, the cutoff can be
chosen after the test. All cutoffs are removed before the limit is used. -/
def HasSplitTail (G : ScalarStressKernel 2 (Fin 2)) (Δ B : ℝ) : Prop :=
  ∀ (n : ℕ) (f : Fin n → SpinTest 2), (∀ i, HasCompactSupport ⇑(f i)) →
    ∀ A : Point 2 → Tensor, IsWindow A →
      ∃ mask : ℕ → Config 2 (n + 1) → ℝ, CutsCollision mask ∧ SplitTail G Δ B f A mask

/-- Compact moments, primary covariance and identification of the magnetic
sector handle integrability at every positive width. The sole estimate needed
at collisions here is smallness of the *signed* deleted integral. -/
theorem HasSplitTail.limit (ht : HasSplitTail G Δ B)
    (hm : RepresentsCompactMoments μ K) (hk : Conformal K Δ)
    (hG : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (.inl ∘ l) x = K n l x)
    (hs : HasPointSplitting G Δ B) (hb : HasSplitBound G Δ B) : HasInsertionLimit G Δ B := by
  intro n f hf A hA
  obtain ⟨mask, hc, he⟩ := ht n f hf A hA
  have hi : ∀ᶠ h in 𝓝[>] 0, Integrable (splitDensity G Δ B f A h) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact splitDensity_integrable hm hk hG hf hA hh
  exact ⟨hi, he.exists_limit hi hs hb hf hA hc⟩

theorem HasSplitTail.insertion (ht : HasSplitTail G Δ B)
    (hm : RepresentsCompactMoments μ K) (hk : Conformal K Δ)
    (hG : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (.inl ∘ l) x = K n l x)
    (hs : HasPointSplitting G Δ B) (hb : HasSplitBound G Δ B) :
    IsStressInsertion G Δ B (splitInsertion G Δ B) :=
  (ht.limit hm hk hG hs hb).insertion hs hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
