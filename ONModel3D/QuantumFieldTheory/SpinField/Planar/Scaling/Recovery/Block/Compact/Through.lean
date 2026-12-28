module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Packet

/-! # A uniform finite alphabet after passing through a separating layer -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact

open MeasureTheory Filter

variable {Ω : Type} {mA mB : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {μ : Measure Ω} {K D : Ω × Ω → ℝ} {C ε : ℝ} {n : ℕ}

variable [TopologicalSpace Ω] [BorelSpace Ω] [CompactSpace Ω] [T2Space Ω]
    [SecondCountableTopology Ω] [IsProbabilityMeasure μ]
    {P Q : Ω × Ω → ℝ}

/-- Two normalized densities sharing the sample on a separating layer.
The observed fields can be smaller than the domains of these densities. -/
def Through (μ : Measure Ω) (s t : MeasurableSpace Ω) (C : ℝ) : Prop :=
  letI := m
  ∃ P Q, Channel μ P C ∧ Channel μ Q C ∧ Represents μ s t (mixture μ P Q)

theorem number (μ : Measure Ω) [IsProbabilityMeasure μ] (hc : 1 ≤ C) (he : 0 < ε) :
    ∃ N : ℕ, ∀ s t : MeasurableSpace Ω, letI := m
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
  refine ⟨count n (T^2) d,fun s t hs ht₀ ⟨P,Q,hp,hq,hr⟩ => ?_⟩
  let _ : MeasurableSpace Ω := m
  have hi := compact_integrable (μ := μ.prod μ)
    (continuous_mixture (μ := μ) hp.continuous hq.continuous)
  have hx := mixture_nonneg hp hq
  refine ⟨hr.exists_joint hs ht₀ hi hx,fun K h =>
    ⟨(mixture_moment hp hq).project hx h.nonneg (h.project hs ht₀ hi hr),?_⟩⟩
  exact he' ▸ h.discretize hs ht₀ hp hq hr ht ht' hδ hn hn' hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact
end
