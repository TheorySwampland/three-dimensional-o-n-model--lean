module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel.Bottom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Singlet.Read

/-! The essential lower bound of any singlet spectral measure is a
true Hilbert projection cutoff of the centered trace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel

open Critical
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Foundation Filter MeasureTheory Stress Stress.Geometry
open Stress.Insertion Stress.Insertion.Radial
open Dose.Leg (Magnetic)
open Dose.Neutral.Dipole (unitAxis axis_unit point_unit position position_radius
  antipodal vacuum order doublet shot)
open Crossing.Mobius (frame point point_injective Interior)
open Trigonometric (Equivariant)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ t s e : ℝ} {x : Point 2} {z : ℂ} {P : FieldLaw 2}
    {S : LatticeFamily}

open Crossing (Spectrum Resolution interior_real partialWave_real)

variable (h : Dose.Leg.Geometry K Δ) (hv : Pair.UnitVacuum K Δ)
    {μ : Spectrum} (hr : Resolution (K 4) Δ μ)

include h hv in
theorem shot_read (ht : 0 < t) (hu : t < 1) (hs : UnitRadius s) :
    ⟪shot K Δ t unitAxis,flow (magneticExtension K) Δ s (shot K Δ t unitAxis)⟫_ℝ =
      Bond.Singlet.read K Δ (t^2*s) := by
  have hh := (readings h ht hu (norm_one (α := ℂ)) hs (mul_one _) hv).1
  rw [response,Dose.Neutral.Dipole.point_one] at hh
  rw [shot_eq K Δ ht axis_unit,hh,Bond.Singlet.read,pattern_color,pattern_color,
    alternating_color,reversed_color]
  ring

include hr in
theorem read_weight {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    Bond.Singlet.read K Δ u = Bond.Singlet.weight μ u := by
  have hi := interior_real hu hu'
  unfold Bond.Singlet.read
  rw [hr.alternate _ hi,hr.reverse _ hi]
  have he : Spectrum.value μ u .singlet = 1 + Bond.Singlet.weight μ u := by
    simp only [Spectrum.value,ite_true,Bond.Singlet.weight,partialWave_real hu]
  linarith only [he]

include h hv hr in
theorem shot_weight (ht : 0 < t) (hu : t < 1) :
    ‖shot K Δ t unitAxis‖^2 = Bond.Singlet.weight μ (t^2) := by
  have he := shot_read h hv ht hu unit_one
  rw [flow_one h.conformal h.bounded,mul_one,real_inner_self_eq_norm_sq] at he
  exact he.trans (read_weight hr (sq_pos_of_pos ht) (pow_lt_one₀ ht.le hu (by decide)))

include h hv hr in
theorem shot_decay (he : ∀ᵐ x ∂μ .singlet, e ≤ x.1)
    (ht : 0 < t) (hu : t < 1) (hs : UnitRadius s) :
    ‖flow (magneticExtension K) Δ s (shot K Δ t unitAxis)‖ ≤
      s^e * ‖shot K Δ t unitAxis‖ := by
  have ht₀ := sq_pos_of_pos ht
  have ht₁ : t^2 < 1 := pow_lt_one₀ ht.le hu (by decide)
  have h₀ := mul_pos ht₀ (hs.mul hs).1
  have h₁ := (mul_le_of_le_one_right ht₀.le (hs.mul hs).2).trans_lt ht₁
  apply le_of_sq_le_sq _ (mul_nonneg (Real.rpow_nonneg hs.1.le _) (norm_nonneg _))
  rw [← real_inner_self_eq_norm_sq,flow_inner h.conformal h.bounded hs hs,
    shot_read h hv ht hu (hs.mul hs),read_weight hr h₀ h₁,mul_pow,shot_weight h hv hr ht hu,
    Bond.Singlet.weight,Bond.Singlet.weight,← integral_const_mul]
  refine integral_mono_ae (hr.axis_integrable h₀ h₁ _)
    ((hr.axis_integrable ht₀ ht₁ _).const_mul _) ?_
  filter_upwards [he] with x hx
  rw [Real.mul_rpow ht₀.le (hs.mul hs).1.le,mul_comm,sq (s^e),← Real.mul_rpow hs.1.le hs.1.le]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge
    (hs.mul hs).1 (hs.mul hs).2 hx) (Real.rpow_nonneg ht₀.le _)

include h hv hr in
theorem of_support (he : ∀ᵐ x ∂μ .singlet, e ≤ x.1) : Floor K Δ e := by
  intro t ht hu p hp x hx
  have h₀ : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hl := ((h₀.rpow_const_nhds_zero (sub_pos.mpr hp)).const_mul ‖x‖).mul_const
    ‖shot K Δ t unitAxis‖
  rw [mul_zero,zero_mul] at hl
  apply abs_nonpos_iff.mp
  refine ge_of_tendsto hl ?_
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds one_pos)] with r h₁ h₂
  have hs : UnitRadius r := ⟨h₁,(show r < 1 from h₂).le⟩
  refine ((band_estimate h.conformal h.bounded hx hs _).trans
    (mul_le_mul_of_nonneg_left (shot_decay h hv hr he ht hu hs)
      (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hs.1.le _)))).trans_eq ?_
  rw [sub_eq_add_neg,Real.rpow_add hs.1]
  ring

include h in
theorem Floor.decay (hf : Floor K Δ e) (he : 0 < e)
    (ht : 0 < t) (hu : t < 1) (hs : UnitRadius s) :
    ‖flow (magneticExtension K) Δ s (shot K Δ t unitAxis)‖ ≤
      s^e * ‖shot K Δ t unitAxis‖ := by
  have hp := Real.continuous_const_rpow hs.1.ne'
  have hl : Tendsto (fun q : ℝ => s^q * ‖shot K Δ t unitAxis‖) (𝓝[<] e)
      (𝓝 (s^e * ‖shot K Δ t unitAxis‖)) :=
    (hp.continuousAt.continuousWithinAt.tendsto.mul_const _)
  refine ge_of_tendsto hl ?_
  filter_upwards [Ioo_mem_nhdsLT he] with b hb
  exact Stress.Multiple.Expansion.orthogonal_decay h.conformal h.bounded hb.1.le hs
    (hf t ht hu b hb.2)

include h hv hr in
theorem Floor.support (hf : Floor K Δ e) (he : 0 < e) :
    ∀ᵐ x ∂μ .singlet, e ≤ x.1 := by
  let t := (1/2:ℝ)
  let u := shot K Δ t unitAxis
  have ht : 0 < t := by norm_num [t]
  have hu : t < 1 := by norm_num [t]
  have ht' := sq_pos_of_pos ht
  apply Crossing.threshold_of_power (C := ‖u‖^2 / (t^2)^e)
  filter_upwards [Ioo_mem_nhdsGT ht'] with r h'
  obtain ⟨h₁,h₂⟩ := h'
  have h₃ := h₂.trans (pow_lt_one₀ ht.le hu (by decide))
  have hs : UnitRadius (r/t^2) :=
    ⟨div_pos h₁ ht', (div_le_one ht').mpr h₂.le⟩
  have hm := shot_read h hv ht hu hs
  rw [mul_div_cancel₀ _ ht'.ne',read_weight hr h₁ h₃] at hm
  refine ⟨hr.axis_integrable h₁ h₃ _,?_⟩
  rw [show (∫ x, r ^ x.1 ∂μ .singlet) = _ from hm.symm]
  refine ((le_abs_self _).trans ((abs_real_inner_le_norm ..).trans
    (mul_le_mul_of_nonneg_left (hf.decay h he ht hu hs) (norm_nonneg _)))).trans_eq ?_
  rw [Real.div_rpow h₁.le ht'.le]
  unfold u
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel
end
