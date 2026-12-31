module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Primary.Spectrum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole.Scale

/-! Subtract the spin-zero atom before changing the direction of
the dipole. The error estimate is uniform over the entire sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Primary

open QuantumFieldTheory.SpinField Filter MeasureTheory QFTInfra.Foundation
open Critical Planar.Scaling Planar.Scaling.Thermal
open Critical.Interaction hiding radius
open Dose.Leg (Magnetic Geometry)
open Dose.Neutral.Dipole
open Planar.Stress Planar.Stress.Insertion.Radial Planar.Stress.Geometry
open scoped Topology InnerProductSpace
open Crossing (angular_cos zonal)
open Crossing.Spectrum (partialWave)
open Crossing.Mobius (point)

variable {Q : FieldLaw 2} {Δ d t : ℝ} {μ : Crossing.Spectrum}
    {r : Bond.Radial Q Δ μ} {y : Magnetic r.K Δ}
    (h : Visible r d y) (hg : Geometry r.K Δ)

include r in
private theorem angular_atom {z : ℂ} (hz : ‖z‖ = t) (ht : 0 < t) (ht' : t < 1) (d : ℝ) :
    (μ .singlet).real {(d,0)} * (2 * t^d) ≤
      Bond.Singlet.weight μ t + ∫ x, partialWave z x ∂μ .singlet := by
  have hi := r.resolution.axis_integrable ht ht' .singlet
  have hu := r.resolution.integrable z ⟨norm_pos_iff.mp (hz.symm ▸ ht),
    hz.trans_lt ht'⟩ .singlet
  rw [Bond.Singlet.weight,← integral_add hi hu,← smul_eq_mul,
    ← integral_indicator_const _ (measurableSet_singleton _)]
  apply integral_mono_of_nonneg _ (hi.add hu)
  · filter_upwards with x
    by_cases hx : x ∈ ({(d,0)} : Set (ℝ × ℕ))
    · rw [Set.indicator_of_mem hx,Set.mem_singleton_iff.mp hx]
      have he : zonal 0 z.arg = 1 := by rw [← angular_cos]; simp [Crossing.angular]
      simp only [partialWave,hz,he,mul_one,two_mul,Pi.add_apply,le_refl]
    rw [Set.indicator_of_notMem hx,Pi.add_apply]
    exact neg_le_iff_add_nonneg'.mp (abs_le.mp (angular_bound hz x)).1
  filter_upwards with x
  exact Set.indicator_nonneg (fun _ _ => mul_nonneg zero_le_two
    (Real.rpow_nonneg ht.le d)) x

include hg

theorem Visible.direction_bound {v : Point 2} (hv : radius v = 1)
    (ht : 0 < t) (ht' : t < 1) :
    ‖shot r.K Δ t unitAxis - shot r.K Δ t v‖^2 ≤
      4 * (Bond.Singlet.weight μ (t^2) - (μ .singlet).real {(d,0)} * (t^2)^d) := by
  obtain ⟨z,U,hz,hU,ha,hb⟩ := complex_direction hv
  have he : ‖((t^2:ℝ):ℂ)*z‖ = t^2 := by
    rw [norm_mul,hz,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg t)]
  have h₀ := sq_pos_of_pos ht
  have h₁ := pow_lt_one₀ ht.le ht' (by decide : (2:ℕ) ≠ 0)
  have hh := spatial_inner hg.conformal hU (shot r.K Δ t unitAxis) (shot r.K Δ t (point z))
  rw [move_shot hg hU axis_unit ht ht',ha,move_shot hg hU (point_unit hz) ht ht',hb,
    cross_shot r hg hz ht ht'] at hh
  rw [norm_sub_sq_real,shot_size r hg ht ht' hv,shot_size r hg ht ht' axis_unit,
    Bond.Singlet.read_eq r h₀ h₁,hh]
  linarith only [angular_atom (r := r) he h₀ h₁ d]

include h in
theorem Visible.direction_limit {v : Point 2} (hv : radius v = 1) :
    Tendsto (fun t => ‖shot r.K Δ t unitAxis - shot r.K Δ t v‖ / t^d)
      (𝓝[>] 0) (𝓝 0) := by
  have hs : Tendsto (fun t : ℝ => t^2) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using
      ((tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun t : ℝ => t)
        (𝓝[>] 0) (𝓝 0)).pow 2),
      (eventually_mem_set.mpr self_mem_nhdsWithin).mono fun _ ht => sq_pos_of_pos ht⟩
  have ha := h.atom
  rw [Dose.Neutral.Dipole.amplitude, Real.sq_sqrt (Real.sqrt_pos.mp h.positive).le] at ha
  have hl := (h.profile.weight r hg).comp hs
  rw [← ha] at hl
  have hl := (hl.sub_const ((μ .singlet).real {(d,0)})).const_mul 4
  rw [sub_self,mul_zero] at hl
  have ha := hl.sqrt
  rw [Real.sqrt_zero] at ha
  refine squeeze_zero_norm' ?_ ha
  filter_upwards [eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one)] with t ht
  rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs,div_pow,← Real.rpow_mul_natCast ht.1.le,
    mul_comm d,Real.rpow_natCast_mul ht.1.le]
  apply Real.sqrt_le_sqrt
  have hp := Real.rpow_pos_of_pos (sq_pos_of_pos ht.1) d
  have hb := Visible.direction_bound (d := d) hg hv ht.1 ht.2
  simp only [Function.comp_apply]
  rw [div_le_iff₀ hp,mul_assoc,sub_mul,div_mul_cancel₀ _ hp.ne']
  exact hb

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Primary
end
