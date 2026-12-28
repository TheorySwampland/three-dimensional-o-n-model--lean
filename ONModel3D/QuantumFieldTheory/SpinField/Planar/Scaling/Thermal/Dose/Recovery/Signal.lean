module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere.Scale.Critical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Stationary.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Stationary.Canonical

/-! The ratio is fixed using only the original critical mesh.
Compactness of the magnetic flow proves that the two limits
exist, with a nonvanishing first response at radius one half. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Uniqueness (Realizes)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {u v : ℕ → ℕ} {Q : FieldLaw 2} {Δ d e : ℝ}

open Bond.Stationary (Tests Detects signal signal_limit detects_iff)
open Equator.Rigid (line normalizedKernel)
open Neutral.Dipole (Profile amplitude)
open Stress Stress.Insertion.Radial
open Crossing (Spectrum)
open Leg (Geometry Magnetic)

def response (u : ℕ → ℕ) (hu : ∀ i, 0 < u i) (s t : ℝ) :=
  limUnder atTop fun i => signal (reciprocal (u i) (hu i)) t s

def ratio (u : ℕ → ℕ) (hu : ∀ i, 0 < u i) :=
  limUnder (𝓝[>] (0:ℝ)) fun t => response u hu (1/4) t / response u hu (1/2) t

variable {μ : Spectrum} {s : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (h : Realizes ν S p u Q) (hs : Scales Q Δ)
    (r : Bond.Radial Q Δ μ) (hr : r.K = normalizedKernel Q)
    (hg : Geometry r.K Δ) {y : Magnetic r.K Δ} (hy : Profile r.K Δ d y)
include hν hS hp h hs hr hg hy

theorem response_limit (hs' : 0 < s) (hs'' : s ≤ 1) :
    Tendsto (response u h.pos s) (𝓝[>] 0) (𝓝 (amplitude r.K Δ d y * s^d)) := by
  refine (hy.signal r hg hs').congr' ?_
  filter_upwards [eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one)] with t ht
  exact (signal_limit hν hS hp h (Bond.Stationary.axial_pos r) hs r hr ht.1 ht.2
    hs' hs'').limUnder_eq.symm

theorem ratio_limit :
    Tendsto (fun t => response u h.pos (1/4) t / response u h.pos (1/2) t)
      (𝓝[>] 0) (𝓝 ((1/2:ℝ)^d)) := by
  have hh := response_limit hν hS hp h hs r hr hg hy
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  have hq := response_limit hν hS hp h hs r hr hg hy
    (by norm_num : (0:ℝ) < 1/4) (by norm_num)
  have ha := hy.amplitude_pos
  have ht := hq.div hh (mul_pos ha (by positivity)).ne'
  have he : (1/4:ℝ)^d = (1/2:ℝ)^d * (1/2:ℝ)^d := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  rw [he,← mul_assoc,mul_div_cancel_left₀ _ (mul_pos ha (by positivity)).ne'] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery
end
