module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Spectrum
import all ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat.Profile

/-! Extraction of the continuum spectrum with a different axial
profile in each row. Its additive error is bounded by a constant
times the reciprocal of the same row's susceptibility. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram QFTInfra.Foundation
open OrderedPhase OrderedPhase.Spectral OrderedPhase.Flat
open NonGaussian (betaChi)
open scoped Topology

variable {D : ℝ} {P : FieldLaw 2}

theorem InWindow.profile (h : InWindow D P) :
    ∃ (B : ℝ → ℝ) (v : Point 2 → ℝ), ContinuumProfile P first B v := by
  obtain ⟨b,u,hu,hm,hl⟩ := h
  choose w A hw ha using fun i => exists_spectrum_probe (input (b i)).reflected first
  let s (i : ℕ) := multiplier (b i) (u i)
  let R (i : ℕ) := scale (u i)
  let F (i : ℕ) := renormalizedProfile (A i) (s i) (R i)
  have hF (i : ℕ) : F i 1 ≤ 27 := rescaled_one_le (hw i) (ha i) _
  obtain ⟨φ, B, hφ, hB, ht⟩ := exists_subseq_shape
    (fun i => shape_renormalized (ha i).axial (s i) (R i)) hF
  have hR : Tendsto (R ∘ φ) atTop atTop := (grows hu).comp hφ.tendsto_atTop
  have hr : Tendsto (fun j => (R (φ j)).val) atTop atTop := tendsto_Ioi_atTop.mp hR
  let v (j : ℕ) := renormalizedDensity (w (φ j)) (s (φ j)) (R (φ j))
  have hv (j : ℕ) : Controlled 27 (v j) :=
    renormalizedDensity_controlled (hw _) (ha _) _ _ (hF _)
  have herr : Tendsto (fun i => (s i / (R i).val)^2 * (2 * A i 1)) atTop (𝓝 0) := by
    have hbound (i : ℕ) : A i 1 ≤ 27 * X betaChi 1 := profile_one_le (hw i) (ha i)
    have hpos (i : ℕ) : 0 ≤ A i 1 := (ha i).axial.nonneg _ ⟨one_pos, le_rfl⟩
    refine squeeze_zero (fun i => mul_nonneg (sq_nonneg _) (mul_nonneg zero_le_two (hpos i)))
      (fun i => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hbound i) zero_le_two)
        (sq_nonneg _)) ?_
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] using
      ((multiplier_small hu hm).pow 2).mul_const (2 * (27 * X betaChi 1))
  obtain ⟨ψ, g, hψ, hg, hb, hlim⟩ := exists_controlled_limit hv
    (hB.controlled continuous_oneNorm norm_le_oneNorm)
    (hB.controlled continuous_norm fun _ => le_rfl)
    (L := fun j q => F (φ j) (oneNorm q) - (s (φ j) / (R (φ j)).val)^2 * (2 * A (φ j) 1))
    (U := fun j q => F (φ j) ‖q‖)
    (by
      filter_upwards [ae_frequency_pos] with q hq
      simpa only [sub_zero,F,Function.comp_apply] using
        (ht _ (hq.trans_le (norm_le_oneNorm q))).sub (herr.comp hφ.tendsto_atTop))
    (by filter_upwards [ae_frequency_pos] with q hq; exact ht _ hq)
    (by
      filter_upwards [ae_all_iff.mpr fun j =>
        renormalizedDensity_lower (ha (φ j)) (s (φ j)) (R (φ j))] with q hq
      filter_upwards [hr.eventually_ge_atTop (oneNorm q)] with j hj
      exact hq j hj)
    (by
      filter_upwards [ae_all_iff.mpr fun j =>
        renormalizedDensity_upper (ha (φ j)) (s (φ j)) (R (φ j))] with q hq
      exact .of_forall hq)
  have hc : Controlled (B 1) g := by
    refine ⟨hg, ?_⟩
    filter_upwards [hb,ae_frequency_pos] with q hq hp
    rw [Real.norm_of_nonneg ((hB.nonneg _ (hp.trans_le (norm_le_oneNorm q))).trans hq.1)]
    exact hq.2.trans (hB.le_one hp)
  refine ⟨B,g,hB.nonneg,hB.decreasing,hB.weighted,hg,hb,hc.integrable,fun f hf => ?_⟩
  have hd := (tendsto_controlled_difference hv
    (fun j _ hq => renormalizedDensity_eq_zero (ha (φ j)) _ _ hq) hR f hf
    (fun j => integrable_renormalized (hw (φ j)) _ _ f hf)).comp hψ.tendsto_atTop
  have hsum := hd.add (hlim f hf)
  simp only [Function.comp_apply, sub_add_cancel, zero_add] at hsum
  exact tendsto_nhds_unique
    ((tendsto_variance hl hw f hf).comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop)) hsum

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
