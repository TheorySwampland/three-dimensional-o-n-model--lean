module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Strong
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Sampling

/-! Bounded continuous approximants of the ordinary unbounded magnetic
dipole. A second moment of this observable is a fourth field moment,
so higher uniform integrability is unnecessary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical Filter MeasureTheory
open Collision (HasProducts)
open scoped InnerProductSpace Topology

variable {Q : FieldLaw 2} (H : Infrared.Dipole)

theorem integrable_dipole_sq (hQ : HasProducts Q) :
    Integrable (fun ω => H.read ω ^ 2) Q.toMeasure := by
  simpa only [sq] using (H.product hQ H).1

theorem dipole_memLp (hQ : HasProducts Q) : MemLp H.read 2 Q.toMeasure :=
  (memLp_two_iff_integrable_sq H.continuous_read.aestronglyMeasurable).mpr
    (integrable_dipole_sq H hQ)

def dipole (hQ : HasProducts Q) : Magnetic Q :=
  (dipole_memLp H hQ).toLp H.read

theorem dipole_sq (hQ : HasProducts Q) :
    ‖dipole H hQ‖ ^ 2 = ∫ ω, H.read ω ^ 2 ∂Q.toMeasure := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(dipole_memLp H hQ).coeFn_toLp] with ω hω
  rw [dipole, hω, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

def clip (n : ℕ) : Test :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun ω => max (-(n : ℝ)) (min n (H.read ω)))
    (continuous_const.max (continuous_const.min H.continuous_read)) n fun ω => by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self (Nat.cast_nonneg n)) (min_le_left _ _)⟩

theorem clip_pair (n : ℕ) (ω : Field 2) :
    0 ≤ clip H n ω * (H.read ω - clip H n ω) := by
  let r := H.read ω
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  change 0 ≤ max (-(n : ℝ)) (min n r) * (r - max (-(n : ℝ)) (min n r))
  rcases le_total (n : ℝ) r with h | h
  · rw [min_eq_left h, max_eq_right (neg_le_self hn)]
    exact mul_nonneg hn (sub_nonneg.mpr h)
  rw [min_eq_right h]
  rcases le_total (-(n : ℝ)) r with hr | hr
  · rw [max_eq_right hr, sub_self, mul_zero]
  · rw [max_eq_left hr]
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hn) (sub_nonpos.mpr hr)

/-- Only the omitted second moment is charged to truncation. -/
theorem dipole_error (hQ : HasProducts Q) (n : ℕ) :
    ‖dipole H hQ - probe Q (clip H n)‖ ^ 2 ≤
      ‖dipole H hQ‖ ^ 2 - ‖probe Q (clip H n)‖ ^ 2 := by
  have hs : 0 ≤ ⟪dipole H hQ - probe Q (clip H n), probe Q (clip H n)⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_nonneg_of_ae
    filter_upwards [Lp.coeFn_sub (dipole H hQ) (probe Q (clip H n)),
      (dipole_memLp H hQ).coeFn_toLp, BoundedContinuousFunction.coeFn_toLp 2 Q.toMeasure ℝ
        (clip H n)] with ω he h₁ h₂
    rw [he, Pi.sub_apply, dipole, probe, h₁, h₂, RCLike.inner_apply, starRingEnd_apply, star_trivial]
    exact clip_pair H n ω
  rw [inner_sub_left, real_inner_self_eq_norm_sq] at hs
  rw [norm_sub_sq_real]
  linarith only [hs]

theorem tendsto_clip_sq (hQ : HasProducts Q) :
    Tendsto (fun n => ‖probe Q (clip H n)‖ ^ 2) atTop (𝓝 (‖dipole H hQ‖ ^ 2)) := by
  simp only [probe_sq, dipole_sq]
  refine tendsto_integral_of_dominated_convergence (fun ω => H.read ω ^ 2)
    (fun n => ((clip H n) * clip H n).continuous.aestronglyMeasurable)
    (integrable_dipole_sq H hQ) (fun n => ae_of_all _ fun ω => ?_)
    (ae_of_all _ fun ω => ?_)
  · change ‖clip H n ω * clip H n ω‖ ≤ _
    rw [← sq, Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith only [clip_pair H n ω, sq_nonneg (H.read ω - clip H n ω)]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop |H.read ω|]
      with n hn
    have he : clip H n ω = H.read ω := by
      change max (-(n : ℝ)) (min n (H.read ω)) = _
      rw [min_eq_right (abs_le.mp hn).2, max_eq_right (abs_le.mp hn).1]
    change H.read ω ^ 2 = clip H n ω * clip H n ω
    rw [he,sq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
end
