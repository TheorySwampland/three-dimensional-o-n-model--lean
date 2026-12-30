module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Through

/-! The finite approximation size only depends on the moment
bound and the requested accuracy. It is chosen before the law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Compact

open MeasureTheory
open Recovery.Block.Compact (Through Joint Moment Approx size count compact_integrable
  continuous_mixture mixture_nonneg mixture_moment)

variable {Ω : Type} [m : MeasurableSpace Ω] {C ε : ℝ}
    [TopologicalSpace Ω] [BorelSpace Ω] [CompactSpace Ω] [T2Space Ω]
    [SecondCountableTopology Ω]

theorem number (hc : 1 ≤ C) (he : 0 < ε) :
    ∃ N : ℕ, ∀ (μ : Measure Ω) [IsProbabilityMeasure μ], ∀ s t : MeasurableSpace Ω, letI := m
      s ≤ m → t ≤ m → Through μ s t C →
      (∃ K, Joint μ s t K) ∧ ∀ K, Joint μ s t K → Moment μ K C ∧ Approx μ t K N ε := by
  let δ := ε/3
  have hδ : 0 < δ := by unfold δ; positivity
  let T := 2*C/δ
  have ht : 0 < T := by unfold T; positivity
  have ht' : 2*C ≤ T*δ := (div_mul_cancel₀ _ hδ.ne').symm.le
  let d := δ/T^2
  have hd : 0 < d := by unfold d; positivity
  have he' : δ+δ+T^2*d = ε := by
    rw [show T^2*d = δ from mul_div_cancel₀ δ (pow_pos ht 2).ne']
    unfold δ
    ring
  obtain ⟨n,hn,hn'⟩ := size hδ (T^2*T^2)
  refine ⟨count n (T^2) d,fun μ _ s t hs ht₀ ⟨P,Q,hp,hq,hr⟩ => ?_⟩
  let _ : MeasurableSpace Ω := m
  have hi := compact_integrable (μ := μ.prod μ)
    (continuous_mixture (μ := μ) hp.continuous hq.continuous)
  have hx := mixture_nonneg hp hq
  refine ⟨hr.exists_joint hs ht₀ hi hx,fun K h =>
    ⟨(mixture_moment hp hq).project hx h.nonneg (h.project hs ht₀ hi hr),?_⟩⟩
  exact he' ▸ h.discretize hs ht₀ hp hq hr ht ht' hδ hn hn' hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Compact
