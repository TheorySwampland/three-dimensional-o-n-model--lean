module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Vacuum.Collision
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! Weak-source limit of the spherical pairing. At fixed source first
remove the chord cutoff. The collision estimates then give a single
integrable bound on the excess over the vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Vacuum

open Filter Real Set MeasureTheory
open scoped Topology

def cut (U : ℝ) (f : ℝ → ℝ) (ε : ℝ) : ℝ :=
  (∫ x in arcsin (ε / 2)..π / 2, polar x * f (2 * sin x)) + π * U ^ 2 / ε

variable {f : ℝ → ℝ} {U K η ε : ℝ}

private theorem angle (hε : ε ∈ Ioo (0 : ℝ) 2) : arcsin (ε / 2) ∈ Ioo 0 (π / 2) :=
  ⟨arcsin_pos.mpr (half_pos hε.1), arcsin_lt_pi_div_two.mpr (by linarith only [hε.2])⟩

private theorem kernel_integrable {a : ℝ} (ha : a ∈ Ioo 0 (π / 2)) :
    IntervalIntegrable kernel volume a (π / 2) := by
  have hk : ContinuousOn kernel (Icc a (π / 2)) :=
    (continuous_mul_log.comp (continuous_cos.pow 2)).continuousOn.div
      (continuous_sin.pow 4).continuousOn
        (fun _ hu => pow_ne_zero _ (sine_pos ⟨ha.1.trans_le hu.1, hu.2⟩).ne')
  exact hk.intervalIntegrable_of_Icc ha.2.le

private theorem split (h : IntegrableOn (excess U f) (Ioo 0 (π / 2)))
    (hε : ε ∈ Ioo (0 : ℝ) 2) :
    cut U f ε = chord U ε + ∫ x in arcsin (ε / 2)..π / 2, excess U f x := by
  have ha := angle hε
  have hi : IntervalIntegrable (excess U f) volume (arcsin (ε / 2)) (π / 2) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ha.2.le).mpr
      (h.mono_set (Ioo_subset_Ioo ha.1.le le_rfl))
  have he : (∫ x in arcsin (ε / 2)..π / 2, polar x * f (2 * sin x)) =
      ∫ x in arcsin (ε / 2)..π / 2, π / 2 * U ^ 2 * kernel x + excess U f x := by
    apply intervalIntegral.integral_congr_Ioo_of_le ha.2.le
    intro x hx
    dsimp only [excess]
    rw [mul_sub, polar_vacuum U ⟨ha.1.trans hx.1, hx.2⟩, add_sub_cancel]
  rw [cut, he, intervalIntegral.integral_add ((kernel_integrable ha).const_mul _) hi,
    intervalIntegral.integral_const_mul, chord]
  ring

theorem Collision.limit (h : Collision f U K η) (hK : 0 ≤ K) (hη : η ∈ Ioc 0 1) :
    Tendsto (cut U f) (𝓝[>] 0)
      (𝓝 (π ^ 2 / 6 * U ^ 2 + ∫ x in Ioo 0 (π / 2), excess U f x)) := by
  have hi := h.integrable_excess hK hη
  have hi' : IntegrableOn (excess U f) (uIcc 0 (π / 2)) := by
    rw [uIcc_of_le pi_div_two_pos.le, integrableOn_Icc_iff_integrableOn_Ioo]
    exact hi
  have hc := intervalIntegral.continuousOn_primitive_interval_left hi' 0 left_mem_uIcc
  have ha : Tendsto (fun ε : ℝ => arcsin (ε / 2)) (𝓝[>] 0) (𝓝[uIcc 0 (π / 2)] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have ht : Continuous (fun ε : ℝ => arcsin (ε / 2)) :=
        continuous_arcsin.comp (continuous_id.div_const 2)
      simpa using (ht.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 by norm_num)] with ε he
      rw [uIcc_of_le pi_div_two_pos.le]
      exact Ioo_subset_Icc_self (angle he)
  have ht := (tendsto_chord U).add (hc.tendsto.comp ha)
  rw [intervalIntegral.integral_of_le pi_div_two_pos.le, integral_Ioc_eq_integral_Ioo] at ht
  refine ht.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 by norm_num)] with ε he using (split hi he).symm

/-- Arbitrarily small positive gain in the collision exponent suffices.
Only the fixed-distance pairing is sent to its vacuum limit. -/
theorem weak_source {F : ℝ → ℝ → ℝ} {I : ℝ → ℝ}
    (hK : 0 ≤ K) (hη : η ∈ Ioc 0 1)
    (h : ∀ᶠ T in 𝓝[>] (0 : ℝ), Collision (F T) U K η ∧
      Tendsto (cut U (F T)) (𝓝[>] 0) (𝓝 (I T)))
    (hf : ∀ r ∈ Ioo (0 : ℝ) 2, Tendsto (fun T => F T r) (𝓝[>] 0) (𝓝 (U ^ 2 / r ^ 6))) :
    Tendsto I (𝓝[>] 0) (𝓝 (π ^ 2 / 6 * U ^ 2)) := by
  have ht : Tendsto (fun T => ∫ x in Ioo 0 (π / 2), excess U (F T) x) (𝓝[>] 0)
      (𝓝 (∫ _x in Ioo 0 (π / 2), (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (h.mono fun _ ht => ht.1.measurable_excess.aestronglyMeasurable) ?_
      (integrable_power K hη.1) ?_
    · filter_upwards [h] with T ht
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx using ht.1.excess_le hK hη.2 hx
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hv := (hf (2 * sin x) (chord_mem hx)).sub_const (U ^ 2 / (2 * sin x) ^ 6)
      rw [sub_self] at hv
      simpa only [excess, mul_zero] using hv.const_mul (polar x)
  rw [integral_zero] at ht
  have hl := ht.const_add (π ^ 2 / 6 * U ^ 2)
  rw [add_zero] at hl
  exact hl.congr' (h.mono fun _ hh => tendsto_nhds_unique (hh.1.limit hK hη) hh.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Vacuum
