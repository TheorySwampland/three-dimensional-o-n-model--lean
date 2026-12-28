module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Scalar.Atom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole.Trace

/-! The angular return has the same leading coefficient as the
axial return, even for a varying direction. Higher angular terms
are bounded by the remaining positive singlet mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole

open Critical Critical.Interaction Filter MeasureTheory Crossing Crossing.Mobius
open NonGaussian.Pairing (WordBound)
open Crossing.Spectrum (partialWave)
open scoped Topology

variable {Q : FieldLaw 2} {Δ e t : ℝ} {μ : Spectrum} {L : Bond.Line Q}

theorem angular_bound {z : ℂ} (hz : ‖z‖ = t) (x : ℝ × ℕ) :
    |partialWave z x| ≤ t^x.1 := by
  rw [partialWave,hz,abs_mul,← angular_cos,abs_of_nonneg
    (Real.rpow_nonneg (hz ▸ norm_nonneg z) _)]
  exact mul_le_of_le_one_right (Real.rpow_nonneg (hz ▸ norm_nonneg z) _)
    (abs_angular_le _ _ fun _ _ _ => Real.abs_cos_le_one _)

theorem angle_limit (r : Bond.Radial Q Δ μ) (hw : WordBound Q)
    (hd : L.Dimension e) (hu : L.Dominates μ)
    (z : ℝ → ℂ) (hz : ∀ a > 0, ‖z a‖ = a) :
    Tendsto (fun t : ℝ => (∫ x, partialWave (z t) x ∂μ .singlet) / t^e)
      (𝓝[>] 0) (𝓝 ((μ .singlet).real {(e,0)})) := by
  let B (x : ℝ × ℕ) := (1/2 : ℝ)^x.1 / (1/2 : ℝ)^e
  have hB : Integrable B (μ .singlet) :=
    (r.resolution.axis_integrable (by norm_num : (0:ℝ) < 1/2)
      (by norm_num) .singlet).div_const _
  have hi : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a ∧ a < 1/2 :=
    eventually_mem_set.mpr (Ioo_mem_nhdsGT (by norm_num))
  have hb {a : ℝ} (ha : 0 < a) (x : ℝ × ℕ) :
      ‖partialWave (z a) x / a^e‖ ≤ a^(x.1-e) := by
    rw [Real.norm_eq_abs,abs_div,Real.rpow_sub ha,abs_of_pos (Real.rpow_pos_of_pos ha e)]
    exact div_le_div_of_nonneg_right (angular_bound (hz a ha) x) (Real.rpow_nonneg ha.le _)
  simp_rw [← integral_div]
  rw [← integral_indicator_one (measurableSet_singleton (e,(0:ℕ)))]
  refine tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hB ?_
  · filter_upwards [hi] with a ha
    have h : Interior (z a) := ⟨norm_pos_iff.mp ((hz _ ha.1).symm ▸ ha.1),
      (hz _ ha.1).trans_lt (by linarith only [ha.2])⟩
    exact ((r.resolution.integrable _ h .singlet).div_const _).aestronglyMeasurable
  · filter_upwards [hi] with a ha
    filter_upwards [r.above hd hu] with x hx
    refine (hb ha.1 x).trans ?_
    unfold B
    rw [← Real.rpow_sub (by norm_num : (0:ℝ) < 1/2)]
    exact Real.rpow_le_rpow ha.1.le ha.2.le (sub_nonneg.mpr hx)
  filter_upwards [r.floor_or_higher hw hd hu] with x hx
  rcases hx with rfl | hx
  · rw [Set.indicator_of_mem (Set.mem_singleton _),Pi.one_apply]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hi] with a ha
    have he : zonal 0 (z a).arg = 1 := by rw [← angular_cos]; simp [angular]
    rw [partialWave,hz _ ha.1,he,mul_one,div_self (Real.rpow_pos_of_pos ha.1 _).ne']
  have hn : x ∉ ({(e,(0:ℕ))} : Set (ℝ × ℕ)) := fun he =>
    hx.ne' (congrArg Prod.fst (Set.mem_singleton_iff.mp he))
  rw [Set.indicator_of_notMem hn]
  have ht := (Real.continuousAt_rpow_const 0 (x.1-e) (.inr (sub_nonneg.mpr hx.le))).tendsto
  rw [Real.zero_rpow (sub_pos.mpr hx).ne'] at ht
  exact squeeze_zero_norm' (hi.mono fun _ ha => hb ha.1 x) (ht.mono_left nhdsWithin_le_nhds)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole
end
