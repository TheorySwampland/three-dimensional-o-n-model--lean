module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Core

/-! The magnetic profile, multiplied by a positive constant and set to zero at the origin, has all core properties. The kernel is unbounded at the origin, since otherwise its ball mass would be cubic. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full

open MeasureTheory Filter QFTInfra.Foundation
open State Long.Cone.Flow
open Harmonic (Limit.Joint)
open Height.Wave (Space)
open scoped Topology
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η α t : ℝ} {v : ℕ → ℕ}
  {U : Space → ℝ}

theorem green_anti (h : Limit.Joint ν η atTop v) (hη : 0 < η) (hη' : η < 1/8) {x y : Space}
    (hx : x ≠ 0) (hh : ‖x‖ ≤ ‖y‖) : lift (green ν v) y ≤ lift (green ν v) x := by
  obtain ⟨μ,hg⟩ := green_yukawa h hη hη'
  have hn := norm_pos_iff.mpr hx
  have hc : 1 ≤ ‖y‖/‖x‖ := (one_le_div hn).mpr hh
  have hc₀ := zero_lt_one.trans_le hc
  have he : green ν v y.ofLp = green ν v ((‖y‖/‖x‖) • x.ofLp) := by
    refine hg.radial.eq ?_
    rw [length_smul hc₀.le]
    change ‖y‖ = ‖y‖/‖x‖ * ‖x‖
    rw [div_mul_cancel₀ _ hn.ne']
  have hd := dilate hg (ofLp_ne hx) hc
  change green ν v y.ofLp ≤ green ν v x.ofLp
  rw [he]
  refine le_trans ?_ hd
  exact le_mul_of_one_le_left (nonneg hg (smul_ne_zero hc₀.ne' (ofLp_ne hx))) hc

theorem core_green (h : Limit.Joint ν η atTop v) (hη : 0 < η) (hη' : η < 1/8) (hα : 0 < α) :
    Core (punch (potential α (green ν v))) := by
  obtain ⟨μ,hg⟩ := green_yukawa h hη hη'
  have hp (x : Space) (hx : x ≠ 0) : 0 < green ν v x.ofLp :=
    Harmonic.Pair.profile_pos h .magnetic (ofLp_ne hx)
  have hi (t : ℝ) : IntegrableOn (punch (potential α (green ν v))) (Metric.ball 0 t) :=
    ((green_integrable h hη.le t).const_mul α).congr (Filter.EventuallyEq.symm (ae_restrict_of_ae (punch_ae _)))
  have hne (x : Space) (hx : x ≠ 0) : punch (potential α (green ν v)) x = α * green ν v x.ofLp :=
    punch_of_ne hx _
  refine ⟨⟨fun x => ?_,fun x => ?_,?_,hi⟩,fun x hx => ?_,fun x y hx hh => ?_,fun c t hc => ?_,?_⟩
  · by_cases hx : x = 0
    · rw [punch,ite_eq_left hx]
    · rw [hne x hx]; exact (mul_pos hα (hp x hx)).le
  · by_cases hx : x = 0
    · rw [hx,neg_zero]
    · rw [hne x hx,hne _ (neg_ne_zero.mpr hx)]
      refine congrArg (α * ·) (hg.radial.eq ?_)
      change ‖-x‖ = ‖x‖
      exact norm_neg x
  · have hc : ContinuousOn (fun x : Space => α * green ν v x.ofLp) {x | x ≠ 0} :=
      continuousOn_const.mul ((Harmonic.Pair.continuous h .magnetic).comp
        (PiLp.continuous_ofLp 2 _).continuousOn fun x hx => ofLp_ne hx)
    exact hc.congr fun x hx => hne x hx
  · rw [hne x hx]; exact mul_pos hα (hp x hx)
  · have hy : y ≠ 0 := norm_pos_iff.mp ((norm_pos_iff.mpr hx).trans_le hh)
    rw [hne x hx,hne y hy]
    exact mul_le_mul_of_nonneg_left (green_anti h hη hη' hx hh) hα.le
  · rw [punch_ball,punch_ball,ball_potential,ball_potential,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (ball_scale hg (green_integrable h hη.le) hc t) hα.le
  · obtain ⟨A,hA,hb⟩ := Harmonic.Pair.powers h
    refine linear_mass (A := α*(A*(2:ℝ)^Long.Profile.gain η)) (γ := Long.Profile.gain η)
      (Long.Profile.gain_lt hη) (by positivity) hi fun x hx h1 => ?_
    have hf := norm_pos_iff.mpr (ofLp_ne hx)
    have hn := norm_pos_iff.mpr hx
    rw [hne x hx,mul_assoc]
    refine mul_le_mul_of_nonneg_left (((hb _ (ofLp_ne hx) ((flat_le x).trans h1)).1).trans ?_) hα.le
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hA.le
    have hg := Long.Profile.gain_gt hη'
    have h2 : ‖x‖/2 ≤ ‖x.ofLp‖ := by linarith only [le_flat x]
    refine (Real.rpow_le_rpow_of_nonpos (half_pos hn) h2 (by linarith)).trans_eq ?_
    rw [Real.div_rpow hn.le zero_le_two,Real.rpow_neg zero_le_two,div_inv_eq_mul,mul_comm]

/-- A point at distance t. -/
def mark (t : ℝ) : Space := t • EuclideanSpace.single 0 1

theorem mark_norm (ht : 0 ≤ t) : ‖mark t‖ = t := by
  rw [mark,norm_smul,Real.norm_of_nonneg ht]
  simp

theorem mark_ne (ht : 0 < t) : mark t ≠ 0 := norm_pos_iff.mp (by rwa [mark_norm ht.le])

/-- The volume of the unit ball. -/
def solid : ℝ := volume.real (Metric.ball (0:Space) 1)

theorem solid_pos : 0 < solid :=
  ENNReal.toReal_pos (Metric.measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne

theorem solid_ball (ht : 0 ≤ t) (x : Space) : volume.real (Metric.ball x t) = t^3 * solid := by
  rw [Measure.real,Measure.addHaar_ball _ _ ht,finrank_euclideanSpace_fin,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  rfl

theorem Core.ball_lower (h : Core U) (ht : 0 < t) : t^3 * solid * U (mark t) ≤ ball U t := by
  rw [← solid_ball ht.le (0:Space),← smul_eq_mul,← setIntegral_const]
  refine integral_mono_ae (integrableOn_const measure_ball_lt_top.ne) (h.integrable t) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae off_zero] with x hx h0
  exact h.anti x _ h0 ((mem_ball_zero_iff.mp hx).le.trans_eq (mark_norm ht.le).symm)

theorem Core.ball_pos (h : Core U) (ht : 0 < t) : 0 < ball U t :=
  (mul_pos (mul_pos (by positivity) solid_pos) (h.pos _ (mark_ne ht))).trans_le (h.ball_lower ht)

/-- The kernel is large near the origin. -/
theorem Core.blow (h : Core U) (K : ℝ) : ∃ t : ℝ, 0 < t ∧ ∀ x, x ≠ 0 → ‖x‖ ≤ t → K ≤ U x := by
  by_contra! hn
  have hb (x : Space) (hx : x ≠ 0) : U x ≤ |K|+1 := by
    obtain ⟨y,hy,hh,hk⟩ := hn ‖x‖ (norm_pos_iff.mpr hx)
    exact ((h.anti y x hy hh).trans hk.le).trans ((le_abs_self K).trans (by linarith))
  have h₁ := h.ball_pos zero_lt_one
  have hC : 0 < (|K|+1)*solid := mul_pos (by positivity) solid_pos
  obtain ⟨t,ht,ht'⟩ := exists_between (lt_min zero_lt_one (div_pos h₁ hC))
  have hl := lt_min_iff.mp ht'
  have hs := h.scale (1/t) t ((one_le_div ht).mpr hl.1.le)
  rw [div_mul_cancel₀ _ ht.ne'] at hs
  have hu : ball U t ≤ (|K|+1) * (t^3 * solid) := by
    rw [← solid_ball ht.le (0:Space),mul_comm,← smul_eq_mul,← setIntegral_const]
    exact setIntegral_mono_ae (h.integrable t) (integrableOn_const measure_ball_lt_top.ne)
      (off_zero.mono fun x hx => hb x hx)
  have hd := (lt_div_iff₀ hC).mp hl.2
  have hm := mul_le_mul_of_nonneg_left hu (show 0 ≤ (1/t)^2 by positivity)
  have he : (1/t)^2 * ((|K|+1) * (t^3 * solid)) = t * ((|K|+1) * solid) := by field_simp
  linarith only [hs,hm,he,hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full
end
