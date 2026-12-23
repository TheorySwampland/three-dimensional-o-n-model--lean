module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State.Radial

/-! Compare the lattice box sums with the Euclidean ball masses of the magnetic profile along a joint limit. The constants do not depend on the shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State

open MeasureTheory Filter QFTInfra.Foundation Threshold
open Harmonic (Limit.Joint Volume.mass)
open Harmonic.Spectrum (Yukawa)
open Height.Wave (Space)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η α s t B : ℝ} {v : ℕ → ℕ}
  {𝒰 : Ultrafilter ℕ} {n : ℕ}

abbrev green (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ → ℕ) :=
  Harmonic.Pair.profile ν atTop v .magnetic

theorem green_yukawa (h : Limit.Joint ν η atTop v) (hη : 0 < η) (hη' : η < 1/8) :
    ∃ μ, Yukawa (green ν v) μ :=
  (Harmonic.Spectrum.representation h hη hη' .magnetic).imp fun _ h => h.1

theorem flat_le (x : Space) : ‖x.ofLp‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i => PiLp.norm_apply_le x i

theorem le_flat (x : Space) : ‖x‖ ≤ 2 * ‖x.ofLp‖ := by
  rw [EuclideanSpace.norm_eq,Real.sqrt_le_left (by positivity),Fin.sum_univ_three]
  have h (i : Fin 3) : ‖x i‖^2 ≤ ‖x.ofLp‖^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x.ofLp i) 2
  linarith only [h 0,h 1,h 2,sq_nonneg ‖x.ofLp‖]

theorem green_integrable (h : Limit.Joint ν η atTop v) (hη : 0 ≤ η) (t : ℝ) :
    IntegrableOn (lift (green ν v)) (Metric.ball 0 t) := by
  have hm := PiLp.volume_preserving_ofLp (Fin 3)
  have hi := Harmonic.Volume.integrable_profile h hη t
  refine IntegrableOn.mono_set ((hm.integrableOn_comp_preimage
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding).mpr hi) fun x hx => ?_
  rw [Set.mem_preimage,mem_ball_zero_iff]
  exact (flat_le x).trans_lt (mem_ball_zero_iff.mp hx)

theorem mass_eq (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ → ℕ) (t : ℝ) :
    Volume.mass ν atTop v t = ∫ x in {x : Space | ‖x.ofLp‖ < t}, lift (green ν v) x := by
  have hm := PiLp.volume_preserving_ofLp (Fin 3)
  have he : {x : Space | ‖x.ofLp‖ < t} = WithLp.ofLp ⁻¹' Metric.ball (0 : Fin 3 → ℝ) t := by
    ext x
    simp
  rw [he]
  exact (hm.setIntegral_preimage_emb
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding (green ν v) _).symm

theorem green_nonneg (h : Limit.Joint ν η atTop v) (hη : 0 < η) (hη' : η < 1/8) :
    ∀ᵐ x : Space, 0 ≤ lift (green ν v) x := by
  obtain ⟨μ,hg⟩ := green_yukawa h hη hη'
  exact off_zero.mono fun _ hx => nonneg hg (ofLp_ne hx)

theorem ball_le_mass (h : Limit.Joint ν η atTop v) (hη : 0 < η) (hη' : η < 1/8) (t : ℝ) :
    ball (lift (green ν v)) t ≤ Volume.mass ν atTop v t := by
  rw [mass_eq,ball]
  refine setIntegral_mono_set ((green_integrable h hη.le (2*t)).mono_set fun x hx => ?_)
    (ae_restrict_of_ae (green_nonneg h hη hη')) (.of_forall fun x hx => ?_)
  · exact mem_ball_zero_iff.mpr ((le_flat x).trans_lt (mul_lt_mul_of_pos_left hx two_pos))
  exact (flat_le x).trans_lt (mem_ball_zero_iff.mp hx)

theorem mass_le_ball (h : Limit.Joint ν η atTop v) (hη : 0 < η) (hη' : η < 1/8) (t : ℝ) :
    Volume.mass ν atTop v t ≤ 4 * ball (lift (green ν v)) t := by
  obtain ⟨μ,hg⟩ := green_yukawa h hη hη'
  have hs := ball_scale hg (green_integrable h hη.le) one_le_two t
  rw [mass_eq]
  refine le_trans (setIntegral_mono_set (green_integrable h hη.le (2*t))
    (ae_restrict_of_ae (green_nonneg h hη hη')) (.of_forall fun x hx => ?_))
    (hs.trans_eq (by norm_num))
  exact mem_ball_zero_iff.mpr ((le_flat x).trans_lt (mul_lt_mul_of_pos_left hx two_pos))

theorem ball_pos (h : Limit.Joint ν η atTop v) (hη : 0 < η) (hη' : η < 1/8) (ht : 0 < t) :
    0 < ball (lift (green ν v)) t := by
  linarith only [Harmonic.Volume.mass_pos h hη.le ht,mass_le_ball h hη hη' t]

/-- The actual box ratios converge at every fixed dyadic depth. -/
theorem ratio_limit (h : Limit.Joint ν η atTop v) (hη : 0 ≤ η) (n : ℕ) :
    Tendsto (fun i => boxSum ν (2^(v i-n)) / boxSum ν (2^(v i))) atTop
      (𝓝 (Volume.mass ν atTop v (((2:ℝ)^n)⁻¹) / Volume.mass ν atTop v 1)) := by
  refine Harmonic.Volume.ratio h hη (tendsto_const_nhds.congr' ?_)
  filter_upwards [h.grows.eventually_ge_atTop n] with i hi
  rw [Nat.cast_pow,Nat.cast_two,eq_div_iff (by positivity),inv_mul_eq_div,div_eq_iff (by positivity),
    ← pow_add,Nat.sub_add_cancel hi]

theorem shell_rate (h : Limit.Joint ν η atTop v) (hη : 0 < η) (hη' : η < 1/8) (hα : 0 < α)
    {A V : ℝ} (hA : 0 < A) (hV : 4*A < V*(α * Volume.mass ν atTop v 1)) (n : ℕ) :
    ∀ᶠ i in atTop, A/(α * ball (lift (green ν v)) (((2:ℝ)^n)⁻¹)) ≤
      V * boxSum ν (2^(v i)) / boxSum ν (2^(v i-n)) := by
  have hr : 0 < ((2:ℝ)^n)⁻¹ := by positivity
  have hm := Harmonic.Volume.mass_pos h hη.le hr
  have h₁ := Harmonic.Volume.mass_pos h hη.le zero_lt_one
  have hb := ball_pos h hη hη' hr
  have hc := mass_le_ball h hη hη' (((2:ℝ)^n)⁻¹)
  have ht := ((ratio_limit h hη.le n).inv₀ (div_pos hm h₁).ne').const_mul V
  refine (ht.eventually_const_lt (u := A/(α * ball (lift (green ν v)) (((2:ℝ)^n)⁻¹))) ?_).mono
    fun i hi => hi.le.trans_eq (by rw [inv_div,mul_div_assoc])
  rw [inv_div,← mul_div_assoc,div_lt_div_iff₀ (mul_pos hα hb) hm]
  calc
    _ ≤ A * (4 * ball (lift (green ν v)) (((2:ℝ)^n)⁻¹)) := mul_le_mul_of_nonneg_left hc hA.le
    _ < _ := by
      have hh := mul_lt_mul_of_pos_right hV hb
      linarith only [hh]

theorem root_limit (h : Limit.Joint ν η atTop v) (hη : 0 < η) (hη' : η < 1/8) (n : ℕ) :
    ∀ᶠ i in atTop, Real.sqrt (ball (lift (green ν v)) (((2:ℝ)^n)⁻¹) / ball (lift (green ν v)) 1) <
      3 * rootMass (boxSum ν) (v i) n := by
  have hr : 0 < ((2:ℝ)^n)⁻¹ := by positivity
  have hm := Harmonic.Volume.mass_pos h hη.le hr
  have h₁ := Harmonic.Volume.mass_pos h hη.le zero_lt_one
  have hb := ball_pos h hη hη' zero_lt_one
  have ht := (ratio_limit h hη.le n).sqrt.const_mul 3
  refine ht.eventually_const_lt (lt_of_le_of_lt (b := 2 * Real.sqrt (Volume.mass ν atTop v
    (((2:ℝ)^n)⁻¹) / Volume.mass ν atTop v 1)) ?_ ?_)
  · rw [Real.sqrt_le_left (by positivity),mul_pow,Real.sq_sqrt (div_pos hm h₁).le,
      ← mul_div_assoc,div_le_div_iff₀ hb h₁]
    have h₂ := mul_le_mul_of_nonneg_left (mass_le_ball h hη hη' 1)
      (ball_nonneg (green_yukawa h hη hη').choose_spec (((2:ℝ)^n)⁻¹))
    have h₃ := mul_le_mul_of_nonneg_right (ball_le_mass h hη hη' (((2:ℝ)^n)⁻¹)) hb.le
    linarith only [h₂,h₃]
  exact mul_lt_mul_of_pos_right (by norm_num) (Real.sqrt_pos.mpr (div_pos hm h₁))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State
end
