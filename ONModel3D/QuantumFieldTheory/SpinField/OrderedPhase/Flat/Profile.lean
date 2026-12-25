module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat.Definition
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat.Bound
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat.Renormalized
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.ProbeProfile

/-! Existence of the continuum profile for the flat limits of
large-charge/exponent.md. One subsequence gives the limit of the axial
profiles at every positive point, a further one the weak limit of the
densities. The variance identity holds since the full sequence converges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat

open Filter MeasureTheory QFTInfra.Foundation Critical Spectral
open QFTModel.ONModel3D.StatisticalMechanics
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {s : ℕ → ℝ} {R : ℕ → Scale}
  {μ : FieldLaw N}

private theorem Shape.controlled {B : ℝ → ℝ} (h : Shape B) {g : Point 2 → ℝ} (hg : Continuous g)
    (hn : ∀ q, ‖q‖ ≤ g q) : Controlled (B 1) fun q => B (g q) := by
  constructor
  · have hc : ContinuousOn (fun q => B (g q)) {q : Point 2 | 0 < ‖q‖} := fun q hq =>
      ((h.continuousAt ((show 0 < ‖q‖ from hq).trans_le (hn q))).comp
        hg.continuousAt).continuousWithinAt
    have hm := hc.aestronglyMeasurable (μ := volume)
      (isOpen_lt continuous_const continuous_norm).measurableSet
    rwa [Measure.restrict_eq_self_of_ae_mem ae_frequency_pos] at hm
  · filter_upwards [ae_frequency_pos] with q hq
    have hp := hq.trans_le (hn q)
    rw [Real.norm_of_nonneg (h.nonneg _ hp)]
    exact (h.decreasing hq hp (hn q)).trans (h.le_one hq)

private theorem ScaledLimit.exists_bounded {b : SpinSpace N} {w : Point 2 → ℝ} {A : ℝ → ℝ}
    (h : ScaledLimit ν s R μ) (hw : Spectrum (corr ν (probe ν b)) w) (ha : SharpProfile w A) :
    ∃ (φ : ℕ → ℕ) (B : ℝ → ℝ) (C : ℝ), Tendsto φ atTop atTop ∧ Shape B ∧
      (∀ j, renormalizedProfile A (s (φ j)) (R (φ j)) 1 ≤ C) ∧ ∀ t : ℝ, 0 < t →
        Tendsto (fun j => renormalizedProfile A (s (φ j)) (R (φ j)) t) atTop (𝓝 (B t)) := by
  obtain ⟨f, hf, _, h1⟩ := exists_window_plateau 0
  have hf0 : f ≠ 0 := fun h0 => by simpa [h0] using h1 0 norm_zero.le
  obtain ⟨C, hC⟩ := exists_profile_bound h.grows
    (fun k => shape_renormalized ha.axial (s k) (R k))
    (fun k => renormalizedDensity_nonneg hw (s k) (R k))
    (fun k => renormalizedDensity_coarse ha (s k) (R k)) hf0
    (fun k => integrable_renormalized hw (s k) (R k) f hf) (h.tendsto_variance hw f hf)
  obtain ⟨n, hn⟩ := eventually_atTop.mp hC
  obtain ⟨φ, B, hφ, hB, ht⟩ := exists_subseq_shape
    (F := fun k => renormalizedProfile A (s (k + n)) (R (k + n)))
    (fun k => shape_renormalized ha.axial _ _) (fun k => hn _ (Nat.le_add_left n k))
  exact ⟨fun j => φ j + n, B, C, (tendsto_add_atTop_nat n).comp hφ.tendsto_atTop, hB,
    fun j => hn _ (Nat.le_add_left n _), ht⟩

theorem ScaledLimit.exists_profile (h : ScaledLimit ν s R μ)
    (hs : Tendsto (fun k => s k / (R k).val) atTop (𝓝 0)) (b : SpinSpace N) :
    ∃ (B : ℝ → ℝ) (u : Point 2 → ℝ), ContinuumProfile μ b B u := by
  obtain ⟨w, A, hw, ha⟩ := exists_spectrum_probe h.reflected b
  obtain ⟨φ, B, C, hφ, hB, hC, ht⟩ := h.exists_bounded hw ha
  have hR := h.grows.comp hφ
  have hgrow : Tendsto (fun j => (R (φ j)).val) atTop atTop := tendsto_Ioi_atTop.mp hR
  let v (j : ℕ) := renormalizedDensity w (s (φ j)) (R (φ j))
  have hv (j : ℕ) : Controlled C (v j) := renormalizedDensity_controlled hw ha _ _ (hC j)
  have herr : Tendsto (fun j => (s (φ j) / (R (φ j)).val) ^ 2 * (2 * A 1)) atTop (𝓝 0) := by
    simpa using ((hs.comp hφ).pow 2).mul_const (2 * A 1)
  obtain ⟨ψ, u, hψ, hu, hb, hl⟩ := exists_controlled_limit hv
    (hB.controlled continuous_oneNorm norm_le_oneNorm)
    (hB.controlled continuous_norm fun _ => le_rfl)
    (L := fun j q => renormalizedProfile A (s (φ j)) (R (φ j)) (oneNorm q) -
      (s (φ j) / (R (φ j)).val) ^ 2 * (2 * A 1))
    (U := fun j q => renormalizedProfile A (s (φ j)) (R (φ j)) ‖q‖)
    (by
      filter_upwards [ae_frequency_pos] with q hq
      simpa only [sub_zero] using (ht _ (hq.trans_le (norm_le_oneNorm q))).sub herr)
    (by
      filter_upwards [ae_frequency_pos] with q hq
      exact ht _ hq)
    (by
      filter_upwards [ae_all_iff.mpr fun j =>
        renormalizedDensity_lower ha (s (φ j)) (R (φ j))] with q hq
      filter_upwards [hgrow.eventually_ge_atTop (oneNorm q)] with j hj
      exact hq j hj)
    (by
      filter_upwards [ae_all_iff.mpr fun j =>
        renormalizedDensity_upper ha (s (φ j)) (R (φ j))] with q hq
      exact .of_forall hq)
  have hc : Controlled (B 1) u := by
    refine ⟨hu, ?_⟩
    filter_upwards [hb, ae_frequency_pos] with q hq hp
    rw [Real.norm_of_nonneg ((hB.nonneg _ (hp.trans_le (norm_le_oneNorm q))).trans hq.1)]
    exact hq.2.trans (hB.le_one hp)
  refine ⟨B, u, hB.nonneg, hB.decreasing, hB.weighted, hu, hb, hc.integrable, fun f hf => ?_⟩
  have hd := (tendsto_controlled_difference hv
    (fun j _ hq => renormalizedDensity_eq_zero ha _ _ hq) hR f hf
    (fun j => integrable_renormalized hw _ _ f hf)).comp hψ.tendsto_atTop
  have hsum := hd.add (hl f hf)
  simp only [Function.comp_apply, sub_add_cancel, zero_add] at hsum
  exact tendsto_nhds_unique
    ((h.tendsto_variance hw f hf).comp (hφ.comp hψ.tendsto_atTop)) hsum

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat
end
