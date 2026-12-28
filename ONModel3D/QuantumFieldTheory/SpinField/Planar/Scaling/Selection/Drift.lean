module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Drift.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Contraction
import Mathlib.Tactic.Positivity

/-! Pairing the drift with a weak primitive gives uniform gain on every
late visit to the chart. No differentiability of the primitive is used. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

open Filter UniqueCFT.Rigidity
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {c b : ℝ}

/-- A flat one-form bounded by the force and positive on it pays for
the true step, with constants independent of the sequence of visits. -/
theorem gain_of_drift {ω : Form E} {U : E → ℝ} {S : Set E} {C K κ D δ : ℝ}
    (h : Primitive S (fun y => ‖f y‖) ω U C) (hs : S ∈ 𝓝 (0 : E))
    (hf : HasStrictFDerivAt f (0 : E →L[ℝ] E) 0)
    (hω : HasStrictFDerivAt ω (0 : E →L[ℝ] E →L[ℝ] ℝ) 0)
    (hκ : 0 < κ) (hbound : ∀ᶠ y in 𝓝 (0 : E), ‖ω y‖ ≤ K * ‖f y‖)
    (hpos : ∀ᶠ y in 𝓝 (0 : E), κ * ‖f y‖ ^ 2 ≤ ω y (f y))
    (hD : 0 ≤ D) (hδ : 0 < δ) (hz : ∀ᶠ y in 𝓝 (0 : E), |U y| ≤ D * ‖f y‖ ^ (1 + δ))
    (hc : 0 < c) (hb : 0 ≤ b) :
    ∃ a > (0 : ℝ), ∃ A > (0 : ℝ), ∀ {l x w ε}, Drift l x w ε f c b →
      ∀ᶠ i in l, Gain w ε (U ∘ x) a A δ i :=
  gain_of_potential hf (half_pos hκ) (by positivity) hD hδ hz
    (h.gain hs hf hω hκ hbound hpos) hc hb

/-- The contraction gives one potential for all the actual steps.
The exponent is in the range needed for the signed power estimate. -/
theorem gain_of_contraction [ProperSpace E] {G : E → E →L[ℝ] E →L[ℝ] ℝ}
    (h : Relative G f) (hgeom : LocalContraction (fun y => ‖f y‖))
    (hc : 0 < c) (hb : 0 ≤ b) :
    ∃ (U : E → ℝ) (δ a A : ℝ), 0 < δ ∧ δ ≤ 1 ∧ 0 < a ∧ 0 < A ∧
      ∀ {l x w ε}, Drift l x w ε f c b → ∀ᶠ i in l, Gain w ε (U ∘ x) a A δ i := by
  obtain ⟨S, hs, U, C, D, δ, hu, hD, hδ, hδ', hz⟩ := primitive_of_contraction h hgeom
  obtain ⟨κ, hκ, hp⟩ := h.positive
  have hf := h.regular.hasStrictFDerivAt h.flat one_ne_zero
  obtain ⟨K, _, r, hr, hball⟩ := h.ball
  have hbound : ∀ᶠ y in 𝓝 (0 : E), ‖paired G f y‖ ≤ K * ‖f y‖ :=
    Eventually.mono (Metric.closedBall_mem_nhds _ hr) (hball r le_rfl).1
  have hpos := (paired_pos h.field.continuousAt hκ hp).mono fun y hy => hy (f y)
  obtain ⟨a, ha, A, hA, hg⟩ := gain_of_drift hu hs hf (paired_flat h.field hf h.vanishes)
    (half_pos hκ) hbound hpos hD hδ hz hc hb
  exact ⟨U, δ, a, A, hδ, hδ', ha, hA, hg⟩

/-- A center potential already includes the two-point estimate and the
slope inequality. The true step need only satisfy the drift bounds. -/
theorem gain_of_center (p : Center f) (hf : HasStrictFDerivAt f (0 : E →L[ℝ] E) 0)
    (hc : 0 < c) (hb : 0 ≤ b) :
    ∃ (U : E → ℝ) (δ a A : ℝ), 0 < δ ∧ δ ≤ 1 ∧ 0 < a ∧ 0 < A ∧
      ∀ {l x w ε}, Drift l x w ε f c b → ∀ᶠ i in l, Gain w ε (U ∘ x) a A δ i := by
  obtain ⟨U, a, L, D, δ, ha, hL, hD, hδ, hδ', hz, hg⟩ := potential_of_center p
  obtain ⟨d, hd, A, hA, he⟩ := gain_of_potential hf ha hL hD hδ hz hg hc hb
  exact ⟨U, δ, d, A, hδ, hδ', hd, hA, he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection
