module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Law
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Calibration at any fixed point of the actual probe action. The
growth margin comes from the lattice axis. No trial on a modular
strip is needed once the law itself is fixed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open Critical Critical.Interaction Collision NonGaussian Orbit

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {η Δ : ℝ}

/-- The field weight in the probe action includes the volume correction. -/
theorem line_of_scales (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hs : Scales Q Δ)
    (r : ℝ) (hr : 0 < r) : line Q r = line Q 1 * r ^ (-2 * Δ) := by
  have h := line_timeAct hν hS hp hQ (Real.log r) one_pos
  rw [mul_one, Real.exp_log hr, (fixed_iff_scales hν hS hp hQ).mpr ⟨_, hs⟩,
    gain_eq_rpow hν hS hp hQ hs] at h
  rw [h, mul_comm (line Q 1)]
  change (Real.exp (-Real.log r) ^ Δ) ^ 2 * _ = _
  rw [Real.exp_neg, Real.exp_log hr, Real.inv_rpow hr.le,
    show -2 * Δ = -(Δ * ↑(2 : ℕ)) by push_cast; ring, Real.rpow_neg hr.le,
    Real.rpow_mul_natCast hr.le, inv_pow]

theorem Growth.calibrated (hg : Growth ν η) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hs : Scales Q Δ) :
    1/2 + η/2 ≤ Δ ∧ Δ ≤ 3/4 - η/2 ∧ 0 < line Q 1 ∧ Calibrated Q Δ := by
  have he := line_of_scales hν hS hp hQ hs
  have hu := hg.unit hν hS hp hQ
  have hb := exponent_bounds (hg.strict hν hS hp hQ) (q := 2 * Δ)
    fun r hr => by rw [he r hr, neg_mul]
  exact ⟨by linarith only [hb.1], by linarith only [hb.2], hu,
    hg.unit_covariance hν hS hp hQ hu he⟩

theorem Growth.fixed (hg : Growth ν η) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ fixed (clusterLaws ν S p) (timeAct p)) :
    1/2 < Law.dimension p Q ∧ Law.dimension p Q < 3/4 ∧
      0 < line Q 1 ∧ Calibrated Q (Law.dimension p Q) := by
  obtain ⟨hl, hu, he⟩ := hg.calibrated hν hS hp hQ.1 ((Law.scales_iff hν hS hp hQ).mpr rfl)
  exact ⟨by linarith only [hl, hg.gap], by linarith only [hu, hg.gap], he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
