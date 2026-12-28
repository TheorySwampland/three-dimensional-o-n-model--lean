module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Selection.Kernel

/-! The interval for an observed thermal line, using the separated
Wick comparison. The auxiliary field in the dot-product unit is only
a positive scalar multiple of the same cluster law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Radial

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.Foundation
open NonGaussian (betaChi)
open NonGaussian.Pairing (WordBound)
open Crossing (Spectrum)
open scoped Topology

variable {Q : FieldLaw 2} {Δ e : ℝ} {μ : Spectrum} {L : Line Q}
    (d : Radial Q Δ μ)

theorem axis_power (t : ℝ) (ht : 0 < t) :
    d.K 2 ![0,0] ![0, Pi.single 0 t] = t ^ (-2*Δ) := by
  have hn : (0 : Point 2) ≠ Pi.single 0 t := by
    intro h
    exact ht.ne (by simpa using congrFun h 0)
  have hr : radius (0 - Pi.single 0 t) = t := by
    simp [radius, Pi.single_apply, Real.sqrt_sq ht.le]
  rw [Crossing.pair_of_axis d.conformal d.axis hn, Collision.powerKernel, hr]

include d

theorem support (hw : WordBound Q) :
    Crossing.Spectrum.Supported μ ∧ ∀ᵐ x ∂μ .singlet, 2*Δ ≤ x.1 := by
  let c := d.unit.val / Real.sqrt 2
  have hc : 0 ≤ c := div_nonneg d.unit.property.le (Real.sqrt_nonneg _)
  have he : (Q.map (fun ω => c • ω)).map (fun ω => Real.sqrt 2 • ω) =
      Q.map (fun ω => d.unit.val • ω) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map (continuous_const_smul _).measurable (continuous_const_smul _).measurable]
    simp only [Function.comp_def, smul_smul, c,
      mul_div_cancel₀ _ (by positivity : Real.sqrt 2 ≠ 0)]
  refine d.resolution.normalized_support (Crossing.rescale_bound hw hc) ?_
    d.separated d.conformal d.axis_power d.spin d.lower
  rw [he]
  exact d.moments

theorem energy_upper (hw : WordBound Q) (hd : L.Dimension e) (ht : L.Dominates μ) :
    e + 1/1000 < min (4*Δ) (11/4) := by
  obtain ⟨C,hC⟩ := ht
  apply d.resolution.expansion.margin d.moments d.separated d.conformal
    (d.support hw).1 d.lower d.upper
  apply Crossing.threshold_of_power (C := C)
  filter_upwards [hC,self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with r h₁ h₂ h₃
  refine ⟨d.resolution.axis_integrable h₂ h₃ _, ?_⟩
  rwa [hd.radial h₂ h₃.le] at h₁

/-- A lower bound for singlet energies bounds their entire radial
return at every radius up to one half. -/
theorem return_bound (hw : WordBound Q) {r : ℝ} (hr : 0 < r) (hu : r ≤ 1/2) :
    (∫ x, r ^ x.1 ∂μ .singlet) ≤
      (∫ x, (1/2 : ℝ) ^ x.1 ∂μ .singlet) * 2^(2*Δ) * r^(2*Δ) := by
  rw [mul_assoc, ← Real.mul_rpow zero_le_two hr.le, ← integral_mul_const]
  have hi := d.resolution.axis_integrable (by norm_num : (0 : ℝ) < 1/2) (by norm_num) .singlet
  refine integral_mono_ae (d.resolution.axis_integrable hr (by linarith) _) (hi.mul_const _) ?_
  filter_upwards [(d.support hw).2] with x hx
  calc
    r ^ x.1 = (1/2 : ℝ) ^ x.1 * (2*r) ^ x.1 := by
      rw [← Real.mul_rpow (by norm_num) (by positivity), show (1/2 : ℝ)*(2*r) = r by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith) hx) (by positivity)

theorem energy_lower (hw : WordBound Q) (hd : L.Dimension e) (hl : L.Visible μ) :
    2*Δ ≤ e := by
  obtain ⟨c,hc,hc'⟩ := hl
  suffices hh : ∀ᵐ x ∂Measure.dirac (e,(0 : ℕ)), 2 * Δ ≤ x.1 by simpa using hh
  apply Crossing.threshold_of_power
    (C := (∫ x, (1/2 : ℝ) ^ x.1 ∂μ .singlet) * 2^(2*Δ) / c)
  filter_upwards [hc',self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))] with r h₁ h₂ h₃
  rw [hd.radial h₂ (by linarith)] at h₁
  refine ⟨integrable_dirac (by simp),?_⟩
  rw [integral_dirac, div_mul_eq_mul_div, le_div_iff₀' hc]
  exact h₁.trans (d.return_bound hw h₂ h₃.le)

variable {ν : State} {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}

theorem interval (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hc : HasFieldLimit atTop (fun i => law ν S z (a i)) Q)
    (hd : L.Dimension e) (ht : L.Dominates μ) (hl : L.Visible μ) :
    2*Δ ≤ e ∧ e + 1/1000 < min (4*Δ) (11/4) := by
  have hw := WordBound.of_tendsto hc
    (Eventually.of_forall fun i => Compact.law_wordBound hν hS z (a i))
  exact ⟨d.energy_lower hw hd hl,d.energy_upper hw hd ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Radial
