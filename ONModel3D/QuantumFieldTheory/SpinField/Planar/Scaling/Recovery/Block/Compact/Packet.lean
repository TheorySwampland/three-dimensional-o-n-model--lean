module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Truncate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Encode

/-! # Uniform clipping and sampling of a two-ended mixture -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact

open MeasureTheory Filter

variable {Ω : Type} {mA mB : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {μ : Measure Ω} {K D : Ω × Ω → ℝ} {C ε : ℝ} {n : ℕ}

variable [TopologicalSpace Ω] [BorelSpace Ω] [CompactSpace Ω] [T2Space Ω]
    [SecondCountableTopology Ω] [IsProbabilityMeasure μ]
    {P Q : Ω × Ω → ℝ}

variable {T d : ℝ}

theorem clipped (hp : Channel μ P C) (hq : Channel μ Q C)
    (ht : 0 < T) (hc : 2*C ≤ T*ε) (he : 0 < ε)
    (hn : 0 < (n:ℝ)) (hn' : (T^2*T^2)^2 ≤ n*ε^2) :
    ∃ u : Fin n → Ω,
    (∫ q, |mixture μ P Q q -
      assemble (n:ℝ)⁻¹ (fun i x => trim T P (x,u i)) (fun i x => trim T Q (x,u i)) q|
      ∂μ.prod μ) ≤ ε+ε := by
  let a := trim T P
  let b := trim T Q
  have ha := continuous_trim T hp.continuous
  have hb := continuous_trim T hq.continuous
  have h (w) : |entry a b w| ≤ T^2*T^2 := by
    have hv := le_min (hp.nonneg (w.1.1,w.2)) (sq_nonneg T)
    have hw := le_min (hq.nonneg (w.1.2,w.2)) (sq_nonneg T)
    rw [abs_of_nonneg (show 0 ≤ entry a b w from mul_nonneg hv hw)]
    exact mul_le_mul (min_le_right _ _) (min_le_right _ _) hw (sq_nonneg _)
  obtain ⟨u,hu⟩ := empirical (μ.prod μ) μ (continuous_entry ha hb) h he hn hn'

  let F := assemble (n:ℝ)⁻¹ (fun i x => a (x,u i)) (fun i x => b (x,u i))
  have hF : Continuous F :=
    continuous_const.mul (continuous_finsetSum _ fun i _ =>
      (ha.comp (continuous_fst.prodMk continuous_const)).mul
        (hb.comp (continuous_snd.prodMk continuous_const)))
  have h₀ := continuous_mixture (μ := μ) ha hb
  have h₁ := compact_integrable (μ := μ.prod μ)
    ((continuous_mixture (μ := μ) hp.continuous hq.continuous).sub h₀).abs
  have h₂ := compact_integrable (μ := μ.prod μ) (h₀.sub hF).abs
  refine ⟨u,(integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
    (h₁.add h₂) (.of_forall fun q => abs_sub_le (mixture μ P Q q) (mixture μ a b q)
      (F q))).trans ?_⟩
  rw [integral_add' h₁ h₂]
  exact add_le_add (truncate hp hq ht hc) hu

theorem Joint.discretize (h : Joint μ mA mB K) (ha : mA ≤ m) (hb : mB ≤ m)
    (hp : Channel μ P C) (hq : Channel μ Q C)
    (hr : Represents μ mA mB (mixture μ P Q))
    (ht : 0 < T) (hc : 2*C ≤ T*ε) (he : 0 < ε)
    (hn : 0 < (n:ℝ)) (hn' : (T^2*T^2)^2 ≤ n*ε^2) (hd : 0 < d) :
    Approx μ mB K (count n (T^2) d) (ε+ε+T^2*d) := by
  obtain ⟨u,hu⟩ := clipped hp hq ht hc he hn hn'
  have hi := compact_integrable (μ := μ.prod μ)
    (continuous_mixture (μ := μ) hp.continuous hq.continuous)
  refine h.finite ha hb hr hi hn hd (sq_nonneg T) ?_ ?_ ?_ ?_ hu
  · exact fun i => ((continuous_trim T hp.continuous).comp
      (continuous_id.prodMk continuous_const)).measurable
  · exact fun i => ((continuous_trim T hq.continuous).comp
      (continuous_id.prodMk continuous_const)).measurable
  · exact fun i x => ⟨le_min (hp.nonneg _) (sq_nonneg T),min_le_right _ _⟩
  · exact fun i x => ⟨le_min (hq.nonneg _) (sq_nonneg T),min_le_right _ _⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact
end
