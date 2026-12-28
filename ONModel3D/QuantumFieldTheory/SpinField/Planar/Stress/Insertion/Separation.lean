module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact.Diagonal

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical Critical.Interaction QFTInfra.Foundation QFTInfra.CFT
open Filter MeasureTheory
open scoped Topology ContDiff

/-! Passage from point splitting to the separated integral of the very same
mixed kernel, with no condition on the kernel at coinciding points. -/

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B : ℝ} {n : ℕ}

namespace Insertion

/-- Away from a null set, point splitting can be tested against each color word. -/
theorem ae_test_limit
    (hd : ∀ᵐ p : Point 2 × Config 2 n, Function.Injective (Fin.cons p.1 p.2))
    (hs : HasPointSplitting G Δ B) (f : Fin n → SpinTest 2)
    {A : Point 2 → Tensor} (hA : IsWindow A) :
    ∀ᵐ p : Point 2 × Config 2 n,
      Tendsto (fun h => splitDensity G Δ B f A h p) (𝓝[>] 0)
        (𝓝 (spinTestDensity f (fun x l y =>
          G (n + 1) (Fin.cons (.inr (A x)) (.inl ∘ l)) (Fin.cons x y)) p)) := by
  filter_upwards [hd] with p hp
  unfold splitDensity spinTestDensity
  exact tendsto_finsetSum _ fun l _ =>
    (hs n (.inl ∘ l) p.2 p.1 hp (A p.1) (hA.2.1 p.1)).mul_const _


/-- The dominated convergence theorem also yields integrability of the
limiting density. A null set of configurations may be discarded. -/
theorem dominated_limit {F : ℝ → Point 2 × Config 2 n → ℝ}
    {F₀ b : Point 2 × Config 2 n → ℝ} (hi : Integrable b)
    (hm : ∀ᶠ h in 𝓝[>] 0, AEStronglyMeasurable (F h) volume)
    (hbound : ∀ᶠ h in 𝓝[>] 0, ∀ p, ‖F h p‖ ≤ b p)
    (ht : ∀ᵐ p, Tendsto (fun h => F h p) (𝓝[>] 0) (𝓝 (F₀ p))) :
    Integrable F₀ ∧ Tendsto (fun h => ∫ p, F h p) (𝓝[>] 0) (𝓝 (∫ p, F₀ p)) := by
  classical
  refine ⟨hi.mono' ?_ ?_,
    (tendsto_integral_filter_of_dominated_convergence b hm
      (hbound.mono fun _ hb' => Eventually.of_forall hb') hi ht)⟩
  · let H := fun r => if AEStronglyMeasurable (F r) volume then F r else 0
    have hH (r : ℝ) : AEStronglyMeasurable (H r) volume := by
      unfold H
      split
      · assumption
      · exact aestronglyMeasurable_zero
    apply aestronglyMeasurable_of_tendsto_ae (𝓝[>] (0 : ℝ)) hH
    filter_upwards [ht] with p hp
    refine hp.congr' ?_
    filter_upwards [hm] with r hr
    rw [show H r = F r from ite_eq_left hr]
  · filter_upwards [ht] with p hp
    exact le_of_tendsto hp.norm (hbound.mono fun _ h' => h' p)

end Insertion

/-- The separated reading follows from ordinary point splitting, compact bounds for
fixed polarizations, and eventual integrability of the split density. -/
theorem HasInsertionLimit.separated (h : HasInsertionLimit G Δ B)
    (hs : HasPointSplitting G Δ B) (hb : HasSplitBound G Δ B)
    {f : Fin n → SpinTest 2} (hf : ∀ i, HasCompactSupport ⇑(f i))
    {A : Point 2 → Tensor} (hA : IsWindow A)
    (hd : ∀ x ∈ tsupport A, ∀ y : Config 2 n, (∀ i, y i ∈ tsupport ⇑(f i)) →
      Function.Injective (Fin.cons x y)) :
    let density := spinTestDensity f fun x l y =>
      G (n + 1) (Fin.cons (.inr (A x)) (.inl ∘ l)) (Fin.cons x y)
    Integrable density ∧ splitInsertion G Δ B n f A = ∫ p, density p := by
  intro density
  have ht := Insertion.ae_test_limit (ae_injective_cons n) hs f hA
  obtain ⟨b, hi, hbound⟩ := Insertion.split_dominator hb hf hA hd
  have hm := (h.limit hf hA).1.mono fun _ hu => hu.aestronglyMeasurable
  obtain ⟨hint, hlim⟩ := Insertion.dominated_limit hi hm hbound ht
  exact ⟨hint, hlim.limUnder_eq⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
