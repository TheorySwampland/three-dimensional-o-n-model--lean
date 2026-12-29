module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Strip.Receipt.Bounded
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Tip.Loss
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Reflect the outer endpoint and compare the two signed pressure tests before averaging. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Real Loop.Probe.Tip.Chart
open UniqueCFT.Entropy.Sweep.ArcLoop
open Loop.Probe

open Loop.Time.Fixed
open UniqueCFT.Geometry (angleWidth)

variable {S : Finset Sweep.Site → ℝ} {M a r κ : ℝ}

private theorem rays (hs : StripEntropy S M) (d r u a : ℝ) :
    r^2 * rim S d r a u = clip S r a (angular S d r u) +
      clip S r a (fun θ => angular S d r u (π-θ)) := by
  have hi := intervalIntegral.integral_add_adjacent_intervals
    (density_integrable hs.site d r u 0 a) (density_integrable hs.site d r u a (π-a))
  have hj := intervalIntegral.integral_add_adjacent_intervals
    (density_integrable hs.site d r u 0 (π-a)) (density_integrable hs.site d r u (π-a) π)
  have hc := intervalIntegral.integral_comp_sub_left (a := 0) (b := a) (density S d r u) π
  rw [sub_zero] at hc
  have he : rim S d r a u = (∫ θ in (0:ℝ)..a, density S d r u θ) +
      ∫ θ in (0:ℝ)..a, density S d r u (π-θ) := by
    rw [hc,rim,Loop.Probe.band,Loop.Probe.band]
    linarith only [hi,hj]
  rw [he,mul_add]
  simp only [clip,density,sin_pi_sub]

theorem mixed_integrable (hs : StripEntropy S M) (r R b a : ℝ) :
    IntegrableOn (mixed S r R b) (Icc 0 a) :=
  Integrable.of_bound (measurable_mixed S measurable_const measurable_const
    measurable_const measurable_id).aestronglyMeasurable M
      (.of_forall fun _ => TwoSided.pressure_bound hs.site ..)

theorem same_integrable (hs : StripEntropy S M) (r X b a : ℝ) :
    IntegrableOn (same S r X b) (Icc 0 a) :=
  Integrable.of_bound (measurable_same S measurable_const measurable_const
    measurable_const measurable_id).aestronglyMeasurable M
      (.of_forall fun _ => TwoSided.pressure_bound hs.site ..)

private theorem diff {p q : ℝ → ℝ} (S : Finset Sweep.Site → ℝ) (r : ℝ) (ha : 0 ≤ a)
    (hp : IntegrableOn p (Icc 0 a)) (hq : IntegrableOn q (Icc 0 a)) :
    |clip S r a p - clip S r a q| ≤ a*(r^2 * ∫ θ in Ioo (0:ℝ) a, |p θ-q θ|) := by
  rw [clip_sub S r ha hp hq,intervalIntegral.integral_of_le ha,integral_Ioc_eq_integral_Ioo,
    abs_mul,abs_of_nonneg (sq_nonneg _),mul_left_comm a]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [← integral_const_mul,← Real.norm_eq_abs]
  have hi : IntegrableOn (fun θ => |p θ-q θ|) (Ioo 0 a) :=
    ((hp.sub hq).mono_set Ioo_subset_Icc_self).abs
  refine norm_integral_le_of_norm_le (hi.const_mul a) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  rw [Real.norm_eq_abs,abs_mul,abs_sub_comm]
  exact mul_le_mul_of_nonneg_right ((abs_sin_le_abs).trans
    ((abs_of_pos hθ.1).trans_le hθ.2.le)) (abs_nonneg _)

theorem angles (hs : StripEntropy S M) (hr : 0 < r) (hk : κ ∈ Ioo (1/2:ℝ) 2)
    (ha : a ∈ Icc 0 (π/2)) (u b : ℝ) :
    |pointRim S u a (κ*r) r - shoulders S b a (κ*r) r| ≤
      6*π*a*(r^2 * bill S .inner u b a κ r + r^2 * bill S .outer u b a κ r) := by
  have hp : IntegrableOn (angular S (κ*r+r) r u) (Icc 0 a) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ha.1).mp (angular_integrable hs.site ..)
  have hq : IntegrableOn (fun θ => angular S (κ*r+r) r u (π-θ)) (Icc 0 a) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ha.1).mp (by
      simpa only [sub_sub_cancel] using
        (angular_integrable hs.site (κ*r+r) r u (π-0) (π-a)).comp_sub_left π)
  have hl := diff S r ha.1 hp (mixed_integrable hs r (κ*r) b a)
  have hv := diff S r ha.1 hq (same_integrable hs r (κ*r+2*r) b a)
  let c := 2*π*((κ*r+r)/r)
  have hc : 0 ≤ c := by
    have hk' : 0 < κ := lt_trans (by norm_num) hk.1
    unfold c
    positivity
  have hu : c ≤ 6*π := by
    rw [show c = 2*π*(κ+1) by unfold c; field_simp]
    linarith only [mul_lt_mul_of_pos_left hk.2 pi_pos]
  have he : pointRim S u a (κ*r) r = c*(r^2 * rim S (κ*r+r) r a u) := by
    unfold c pointRim angleWidth
    field_simp
    ring
  rw [he,rays hs,shoulders,Loop.Time.Fixed.inner,Loop.Time.Fixed.outer,← mul_sub,
    abs_mul,abs_of_nonneg hc,add_sub_add_comm]
  refine (mul_le_mul hu (abs_add_le ..) (abs_nonneg _) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add hl hv) (by positivity : (0:ℝ) ≤ 6*π)).trans_eq ?_
  simp only [bill,← mul_add,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord
end
