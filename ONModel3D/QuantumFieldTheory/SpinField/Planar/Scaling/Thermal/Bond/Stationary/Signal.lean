module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Stationary.Spectrum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Singlet.Positive

/-! Read the normalized dipole at the two reference radii on a
single integer mesh. The positive spectral band ensures the
self-pair in the denominator has a strictly positive limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Stationary

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Equator.Rigid (line normalizedKernel)
open Crossing (Spectrum)
open Reheat.Reconstruction.Spectral (raw raw_limit)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {u : ℕ → ℕ}
    {Q : FieldLaw 2} {Δ r t k : ℝ} {μ : Spectrum}

/-- Take the two charge orientations on the same critical row and
remove the vacuum contribution. -/
def connected (a : Spacing) (r : ℝ) : ℝ := raw .singlet r betaChi a - 1

def signal (a : Spacing) (t r : ℝ) : ℝ :=
  connected a (t*r) / Real.sqrt (connected a (t^2))

def Detects (u : ℕ → ℕ) (hu : ∀ i, 0 < u i) (k : ℝ) : Prop :=
  ∃ c > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ t : ℝ, 0 < t ∧ t < ε ∧
    ∃ᶠ i in atTop,
      let a := reciprocal (u i) (hu i)
      c ≤ signal a t (1/2) ∧ |signal a t (1/4) - signal a t (1/2) * k| < ε

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : Uniqueness.Realizes ν S p u Q) (hu : 0 < line Q 1)
    (hs : Scales Q Δ)
include hν hS hp h hu hs

theorem connected_limit (hr : 0 < r) (hr' : r < 1) :
    Tendsto (fun i => connected (reciprocal (u i) (h.pos i)) r)
      atTop (𝓝 (Singlet.read (normalizedKernel Q) Δ r)) := by
  have ht := (raw_limit (row hν hS hp h hu) hS (spin_scales hu hs)
    .singlet (Crossing.interior_real hr hr')).sub_const 1
  rw [Reheat.Reconstruction.Spectral.ordinate,kernel hν hS hp h.cluster hu] at ht
  exact ht

variable (d : Radial Q Δ μ) (hd : d.K = normalizedKernel Q)
include d hd

theorem signal_limit (ht : 0 < t) (ht' : t < 1) (hr : 0 < r) (hr' : r ≤ 1) :
    Tendsto (fun i => signal (reciprocal (u i) (h.pos i)) t r)
      atTop (𝓝 (Singlet.normalized d.K Δ t r)) := by
  have h₀ := sq_pos_of_pos ht
  have h₁ := pow_lt_one₀ ht.le ht' (by decide : (2:ℕ) ≠ 0)
  have ha := connected_limit hν hS hp h hu hs (mul_pos ht hr)
    ((mul_le_of_le_one_right ht.le hr').trans_lt ht')
  have hb := connected_limit hν hS hp h hu hs h₀ h₁
  rw [← hd] at ha hb
  have hv : 0 < Singlet.read d.K Δ (t^2) := by
    rw [Singlet.read_eq d h₀ h₁]
    exact Singlet.weight_pos d (cluster_wick hν hS hp h.cluster) h₀ h₁
  exact ha.div hb.sqrt (Real.sqrt_pos.mpr hv).ne'

theorem detects_iff : Detects u h.pos k ↔ Singlet.Test d.K Δ k := by
  have hh {s : ℝ} (ht : 0 < s) (ht' : s < 1) :=
    signal_limit hν hS hp h hu hs d hd ht ht' (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  have hq {s : ℝ} (ht : 0 < s) (ht' : s < 1) :=
    signal_limit hν hS hp h hu hs d hd ht ht' (by norm_num : (0:ℝ) < 1/4) (by norm_num)
  constructor
  · rintro ⟨c,hc,hc'⟩
    refine ⟨c,hc,fun ε hε => ?_⟩
    obtain ⟨s,ht,ht',hf⟩ := hc' _ (lt_min zero_lt_one (half_pos hε))
    have ⟨h₁,h₂⟩ := lt_min_iff.mp ht'
    have hlim := hh ht h₁
    have herr := ((hq ht h₁).sub (hlim.mul_const k)).abs
    exact ⟨s,ht,h₂.trans (half_lt_self hε),
      le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds hlim (hf.mono fun _ hv => hv.1),
      (le_of_tendsto_of_tendsto_of_frequently herr tendsto_const_nhds
        (hf.mono fun _ hv => hv.2.le)).trans_lt ((min_le_right ..).trans_lt (half_lt_self hε))⟩
  rintro ⟨c,hc,hc'⟩
  refine ⟨c/2,half_pos hc,fun ε hε => ?_⟩
  obtain ⟨s,ht,ht',hp',he⟩ := hc' _ (lt_min zero_lt_one hε)
  have ⟨h₁,h₂⟩ := lt_min_iff.mp ht'
  have hlim := hh ht h₁
  have herr := ((hq ht h₁).sub (hlim.mul_const k)).abs
  exact ⟨s,ht,h₂,(((hlim.eventually_const_lt ((half_lt_self hc).trans_le hp')).mono fun _ hv => hv.le).and
    (herr.eventually_lt_const (he.trans_le (min_le_right ..)))).frequently⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Stationary
end
