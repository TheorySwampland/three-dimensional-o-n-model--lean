module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect.Return
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Calibration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The physical axis test determines where a higher-word lattice
estimate is needed. It suffices to compare along returns to a law
whose calibrated covariance has already been found on an equality
orbit. No other clusters have to be tested. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open Critical Critical.Interaction Collision MeasureTheory NonGaussian Orbit
open NonGaussian.Harmonic.Pair (axisPoint axis_ne)
open Reflect (Returns)

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {η Δ r : ℝ} {δ m : FieldLaw 2 → ℝ} {w : ℝ → ℝ} {ρ : Measure ℝ}

theorem Calibrated.index (h : Calibrated Q Δ) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (ha : 0 < line Q 1) : Reflect.index Q = Δ := by
  obtain ⟨_, _, hr, hk, _⟩ := Magnetic.reconstructs hν hS hp hQ
  have hl : line Q 2 = line Q 1 * (2:ℝ) ^ (-2 * Δ) := by
    have he := h.pair ha hr.1 hk _ _ (axis_ne two_pos)
    have hh : radius (axisPoint 2 - 0) = 2 := by
      simp [radius, axisPoint, Pi.single_apply, Real.sqrt_sq (show (0:ℝ) ≤ 2 by norm_num)]
    rw [powerKernel, hh] at he
    exact he
  have h₂ := (Real.log_pos (show (1:ℝ) < 2 by norm_num)).ne'
  have h₃ := Real.rpow_pos_of_pos (two_pos (α := ℝ)) (-2 * Δ)
  have he : line Q 1 / line Q 2 = ((2:ℝ) ^ (-2 * Δ))⁻¹ := by rw [hl]; field_simp
  rw [Reflect.index, he, Real.log_inv, Real.log_rpow two_pos]
  field_simp

namespace Experiment

variable [SFinite ρ] (h : Experiment ν S p ρ w δ) (hg : Growth ν η)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) (hr : 0 < r)
    (hu : ∀ P ∈ equality (clusterLaws ν S p) (timeAct p) δ,
      ∀ d : ℝ, 1/2 < d → d < 3/4 → 0 < line P 1 → Calibrated P d → Returns ν S p P)

include h hg hν hS hp hr hu

theorem primary_at_equality (hQ : Q ∈ equality (clusterLaws ν S p) (timeAct p) δ)
    (he : axialReading ρ w (timeAct p r Q) = axialReading ρ w Q) :
    let Δ := (3 - axialReading ρ w Q) / 2
    Scales Q Δ ∧ Conformal (Magnetic.kernel Q) Δ := by
  obtain ⟨h₁, h₂, ha, hc, _⟩ := h.equality_case hg hν hS hp hr Q hQ he
  have hv := hu Q hQ _ (by linarith only [h₁, hg.gap]) (by linarith only [h₂, hg.gap]) ha hc
  have hs := hv.primary hg hν hS hp hQ.1
  rwa [hc.index hν hS hp hQ.1 ha] at hs

theorem returns_axis :
    Law.Axis (clusterLaws ν S p) (timeAct p) δ (axialReading ρ w) r :=
  Law.axis_of_scales hν hS hp hr (h.continuousOn hν hS hp) (h.mono hν hS hp hr)
    fun _ hQ he => ⟨_, (h.primary_at_equality hg hν hS hp hr hu hQ he).1⟩

theorem primary_exists (hi : Increment (clusterLaws ν S p) (timeAct p) m δ)
    (hm : UpperSemicontinuousOn m (clusterLaws ν S p)) :
    ∃ Q ∈ equality (clusterLaws ν S p) (timeAct p) δ,
      let Δ := (3 - axialReading ρ w Q) / 2
      1/2 < Δ ∧ Δ < 3/4 ∧ (∀ t, timeAct p t Q = Q) ∧ Scales Q Δ ∧
        Conformal (Magnetic.kernel Q) Δ ∧ Stress.AllOrders (normalizedLaw Q) (normalizedKernel Q 4) Δ := by
  obtain ⟨Q, hQ, h₁, h₂, ha, hc⟩ := h.power_exists hg hν hS hp hr hi hm
  have hl : 1/2 < (3 - axialReading ρ w Q) / 2 := by linarith only [h₁, hg.gap]
  have hv : (3 - axialReading ρ w Q) / 2 < 3/4 := by linarith only [h₂, hg.gap]
  have ht := (hu Q hQ _ hl hv ha hc).primary hg hν hS hp hQ.1
  rw [hc.index hν hS hp hQ.1 ha] at ht
  exact ⟨Q, hQ, hl, hv, (fixed_iff_scales hν hS hp hQ.1).mpr ⟨_, ht.1⟩,
    ht.1, ht.2, hg.allOrders hν hS hp hQ.1 ht.2⟩

end Experiment
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
