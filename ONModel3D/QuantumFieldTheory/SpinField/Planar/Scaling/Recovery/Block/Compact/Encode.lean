module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Bins

/-! # Reading the approximate density from the second observation alone -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact

open MeasureTheory Filter

variable {Ω : Type} {mA mB : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {μ : Measure Ω} {K D : Ω × Ω → ℝ} {C ε : ℝ} {n : ℕ}

variable {T d : ℝ} {f g : Fin n → Ω → ℝ}

theorem encode (hn : 0 < (n:ℝ)) (hd : 0 < d) (hi : ∀ i, Integrable (f i) μ)
    (hm : ∀ i, Measurable[mB] (g i))
    (hf : ∀ i x, f i x ∈ Set.Icc 0 T) (hg : ∀ i x, g i x ∈ Set.Icc 0 T) :
    ∃ b : Ω → Fin (count n T d), Measurable[mB] b ∧
      ∃ u : Fin (count n T d) → Ω → ℝ, (∀ i, Integrable (u i) μ) ∧
        ∀ q, |assemble (n:ℝ)⁻¹ f g q - u (b q.2) q.1| ≤ T*d := by
  let e : Codes n T d ≃ Fin (count n T d) := Fintype.equivFin _
  let c (x : Ω) : Codes n T d := fun i => bucket T d (g i x)
  have hc : Measurable[mB] c := by
    let _ : MeasurableSpace Ω := mB
    exact Measurable.of_eval fun i => (measurable_bucket T d).comp (hm i)
  let u (j : Fin (count n T d)) (x : Ω) :=
    (n:ℝ)⁻¹ * ∑ i, f i x * value (e.symm j i)
  refine ⟨e ∘ c,(measurable_of_finite e).comp hc,u,?_,?_⟩
  · intro j
    exact (integrable_finsetSum Finset.univ fun i _ => (hi i).mul_const _).const_mul _
  intro q
  change |assemble (n:ℝ)⁻¹ f g q - (n:ℝ)⁻¹ * ∑ i, f i q.1 * value (e.symm (e (c q.2)) i)| ≤ T*d
  rw [e.symm_apply_apply]
  exact bin_error hn hd (fun i => f i q.1) (fun i => g i q.2) (fun i => hf i q.1) (fun i => hg i q.2)

theorem Joint.finite [IsProbabilityMeasure μ] (h : Joint μ mA mB K)
    (ha : mA ≤ m) (hb : mB ≤ m) (hr : Represents μ mA mB D) (hi : Integrable D (μ.prod μ))
    (hn : 0 < (n:ℝ)) (hd : 0 < d) (ht : 0 ≤ T)
    (hc : ∀ i, Measurable (f i)) (hk : ∀ i, Measurable (g i))
    (hf : ∀ i x, f i x ∈ Set.Icc 0 T) (hg : ∀ i x, g i x ∈ Set.Icc 0 T)
    (he : (∫ q, |D q - assemble (n:ℝ)⁻¹ f g q| ∂μ.prod μ) ≤ ε) :
    Approx μ mB K (count n T d) (ε+T*d) := by
  choose u hu hup using fun i => row_exists (μ := μ) ha (hc i) ht (hf i)
  choose v hv hvp using fun i => row_exists (μ := μ) hb (hk i) ht (hg i)
  obtain ⟨b,hb',z,hz,hw⟩ := encode hn hd (fun i => (hu i).integrable)
    (fun i => (hv i).measurable) hup hvp
  refine ⟨b,hb',z,hz,?_⟩
  have h₁ (i) : Integrable (f i) μ := Integrable.of_bound (hc i).aestronglyMeasurable T
    (.of_forall fun x => (Real.norm_of_nonneg (hf i x).1).trans_le (hf i x).2)
  have h₂ (i) : Integrable (g i) μ := Integrable.of_bound (hk i).aestronglyMeasurable T
    (.of_forall fun x => (Real.norm_of_nonneg (hg i x).1).trans_le (hg i x).2)
  have ht' := Row.sum ha hb h₁ h₂ hu hv (n:ℝ)⁻¹
  have hl := (h.loss ha hb hr hi (integrable_assemble _ h₁ h₂) ht').trans he
  have hm := (h.integrable.sub ht'.integrable).abs
  refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
    (hm.add (integrable_const (T*d))) (.of_forall fun q =>
      (abs_sub_le (K q) (assemble (n:ℝ)⁻¹ u v q) _).trans
        (add_le_add le_rfl (hw q)))).trans ?_
  rw [integral_add' hm (integrable_const _),integral_const,probReal_univ,one_smul]
  exact add_le_add hl le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact
end
