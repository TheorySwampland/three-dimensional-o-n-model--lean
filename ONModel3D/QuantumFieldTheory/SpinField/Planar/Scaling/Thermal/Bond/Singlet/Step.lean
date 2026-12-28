module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Scalar

/-! Read the singlet through a normalized small dipole against
two fixed larger dipoles. A sign comparison in the spectral variable
turns their limiting ratio into an inequality at every radial step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Singlet

open Critical Filter MeasureTheory
open Crossing (Spectrum)
open scoped Topology

def weight (μ : Spectrum) (t : ℝ) : ℝ := ∫ x, t ^ x.1 ∂μ .singlet

def overlap (μ : Spectrum) (t r : ℝ) := weight μ (t*r) / Real.sqrt (weight μ (t^2))

/-- Only the readouts at one half and one quarter are prescribed.
Neither a power nor a comparison constant at varying radii is given. -/
def Match (μ : Spectrum) (k : ℝ) : Prop :=
  ∃ (t : ℕ → ℝ) (c : ℝ), Tendsto t atTop (𝓝[>] 0) ∧ 0 < c ∧
    Tendsto (fun n => overlap μ (t n) (1/2)) atTop (𝓝 c) ∧
    Tendsto (fun n => overlap μ (t n) (1/4)) atTop (𝓝 (c*k))

variable {Q : FieldLaw 2} {μ : Spectrum} {Δ e r t : ℝ}

theorem weight_nonneg (μ : Spectrum) (hr : 0 < r) : 0 ≤ weight μ r :=
  integral_nonneg fun _ => (Real.rpow_pos_of_pos hr _).le

private theorem sign (b x : ℝ) (ht : 0 < t) (ht' : t ≤ 1) :
    t ^ b * ((1/2:ℝ)^x - (1/2:ℝ)^b) ≤
      t ^ x * ((1/2:ℝ)^x - (1/2:ℝ)^b) := by
  rcases le_total x b with hh | hh
  · exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge ht ht' hh)
      (sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hh))
  exact mul_le_mul_of_nonpos_right (Real.rpow_le_rpow_of_exponent_ge ht ht' hh)
    (sub_nonpos.mpr (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hh))

theorem tilted (d : Radial Q Δ μ) (b : ℝ) (hr : 0 < r) (hr' : r < 1)
    (ht : 0 < t) (ht' : t ≤ 1) :
    t ^ b * (weight μ (r/2) - (1/2:ℝ)^b * weight μ r) ≤
      weight μ (t*r/2) - (1/2:ℝ)^b * weight μ (t*r) := by
  have hs := mul_pos ht hr
  have hs' := (mul_le_of_le_one_left hr.le ht').trans_lt hr'
  have ih := d.resolution.axis_integrable (half_pos hr) ((half_lt_self hr).trans hr') .singlet
  have ir := d.resolution.axis_integrable hr hr' .singlet
  have ij := d.resolution.axis_integrable (half_pos hs) ((half_lt_self hs).trans hs') .singlet
  have is' := d.resolution.axis_integrable hs hs' .singlet
  let k : ℝ := (1/2:ℝ)^b
  rw [weight,weight,weight,weight,← integral_const_mul k,← integral_const_mul k,
    ← integral_sub ih (ir.const_mul k),← integral_sub ij (is'.const_mul k),← integral_const_mul]
  apply integral_mono ((ih.sub (ir.const_mul k)).const_mul _) (ij.sub (is'.const_mul k))
  intro x
  simp only [Pi.sub_apply]
  have hh := mul_le_mul_of_nonneg_right (sign b x.1 ht ht') (Real.rpow_pos_of_pos hr x.1).le
  rw [show r/2 = r*(1/2) by ring,show t*r/2 = t*r*(1/2) by ring,
    Real.mul_rpow hr.le (by norm_num),Real.mul_rpow hs.le (by norm_num),Real.mul_rpow ht.le hr.le]
  unfold k
  linarith only [hh]

theorem Match.step (h : Match μ ((1/2:ℝ)^e)) (d : Radial Q Δ μ)
    (hr : 0 < r) (hr' : r < 1) :
    weight μ (r/2) ≤ (1/2:ℝ)^e * weight μ r := by
  obtain ⟨t,c,ht,hc,h₁,h₂⟩ := h
  have hv := tendsto_nhdsWithin_iff.mp ht
  have hh (b : ℝ) (hb : b < e) : weight μ (r/2) ≤ (1/2:ℝ)^b * weight μ r := by
    let k : ℝ := (1/2:ℝ)^b
    have hlt : c * (1/2:ℝ)^e < k*c := by
      rw [mul_comm k]
      exact mul_lt_mul_of_pos_left
        (Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hb) hc
    obtain ⟨n,hn,hn',hn''⟩ := (hv.2.and ((hv.1.eventually_lt_const
      (by positivity : (0:ℝ) < 2*r)).and (Tendsto.eventually_lt
        h₂ (h₁.const_mul k) hlt))).exists
    have hn₀ : 0 < t n := hn
    have ht₁ : 0 < t n / (2*r) := by positivity
    have ht₂ := (div_lt_one (show 0 < 2*r by positivity)).mpr hn'
    have hx := tilted d b hr hr' ht₁ ht₂.le
    have he : t n / (2*r) * r = t n * (1/2) := by field_simp
    rw [he,show t n * (1/2) / 2 = t n * (1/4) by ring] at hx
    have hg : weight μ (t n * (1/4)) < k * weight μ (t n * (1/2)) := by
      unfold overlap at hn''
      rw [← mul_div_assoc k] at hn''
      exact lt_of_not_ge fun hle =>
        hn''.not_ge (div_le_div_of_nonneg_right hle (Real.sqrt_nonneg _))
    exact (sub_nonpos.mp (nonpos_of_mul_nonpos_right
      (hx.trans (sub_nonpos.mpr hg.le)) (Real.rpow_pos_of_pos ht₁ b)))
  have ht' := (Real.continuousAt_const_rpow (b := e) (by norm_num : (1/2:ℝ) ≠ 0)).tendsto
  refine ge_of_tendsto ((ht'.mono_left (nhdsWithin_le_nhds (s := Set.Iio e))).mul_const
    (weight μ r)) ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  exact hh b hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Singlet
end
