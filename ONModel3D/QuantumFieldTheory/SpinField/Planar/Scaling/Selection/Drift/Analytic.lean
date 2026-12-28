module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Drift.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Analytic

/-! The analytic force and relative pairing determine a single potential.
For a fixed chart it applies uniformly to all sufficiently late visits. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

open Filter UniqueCFT.Rigidity
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} {f : E → E}

theorem gain_of_analytic {c b : ℝ} (h : Relative G f) (hf : AnalyticAt ℝ f 0)
    (hc : 0 < c) (hb : 0 ≤ b) :
    ∃ (U : E → ℝ) (δ a A : ℝ), 0 < δ ∧ δ ≤ 1 ∧ 0 < a ∧ 0 < A ∧
      ∀ {l x w ε}, Drift l x w ε f c b → ∀ᶠ i in l, Gain w ε (U ∘ x) a A δ i := by
  obtain ⟨U, a, L, D, δ, ha, hL, hD, hδ, hδ', hz, hg⟩ := potential_of_analytic h hf
  have hd := h.regular.hasStrictFDerivAt h.flat one_ne_zero
  obtain ⟨d, hd', A, hA, he⟩ := gain_of_potential hd ha hL hD hδ hz hg hc hb
  exact ⟨U, δ, d, A, hδ, hδ', hd', hA, he⟩

/-- A single neighborhood and a single time threshold work even if
the speed constants in the hypotheses depend on each visiting sequence. -/
theorem gain_of_analytic_visits {X : Type*} [TopologicalSpace X] {Y : ℕ → X} {Q : X}
    [(atTop ⊓ comap Y (𝓝 Q) : Filter ℕ).IsCountablyGenerated]
    {x : ℕ → E} {w ε : ℕ → ℝ} (h : Relative G f) (hf : AnalyticAt ℝ f 0)
    (hv : ∀ σ : ℕ → ℕ, Tendsto σ atTop atTop → Tendsto (Y ∘ σ) atTop (𝓝 Q) →
      ∃ c > (0 : ℝ), ∃ b : ℝ, Drift (map σ atTop) x w ε f c b) :
    ∃ (U : E → ℝ) (δ a A : ℝ), 0 < δ ∧ δ ≤ 1 ∧ 0 < a ∧ 0 < A ∧
      ∃ V ∈ 𝓝 Q, ∀ᶠ i in atTop, Y i ∈ V → Gain w ε (U ∘ x) a A δ i := by
  obtain ⟨c, hc, b, hb, hd⟩ := Drift.of_visits hv
  obtain ⟨U, δ, a, A, hδ, hδ', ha, hA, hg⟩ := gain_of_analytic h hf hc hb
  obtain ⟨s, hs, t, ht, hst⟩ := eventually_inf.mp (hg hd)
  obtain ⟨V, hV, hsub⟩ := mem_comap.mp ht
  refine ⟨U, δ, a, A, hδ, hδ', ha, hA, V, hV, ?_⟩
  filter_upwards [hs] with i hi hv'
  exact hst i ⟨hi, hsub hv'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection
