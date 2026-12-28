module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Fourth.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Fourth.Ratio

/-! A power lower bound on the fourth harmonic along any cofinal
sequence of scale ratios forces the charge floor. No regularity of
the bottom energies across different cluster laws is needed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Fourth

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open NonGaussian.Threshold (betaChi_pos)
open Exclusion (pairing)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {f : RealTest} {u : ℕ → ℕ} {hp : ∀ i, 0 < u i}
  {Q : FieldLaw 2} {Δ e d : ℝ}

theorem Lower.exponent (h : Lower u d) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hf : f ≠ 0) (hu : StrictMono u)
    (hc : Tendsto (fun i => law ν S (probeUnit ν S f)
      (reciprocal (u i) (hp i))) atTop (𝓝 Q))
    (hd : Bond.Detected Q Δ e) : 4*Δ ≤ d := by
  by_contra! hl
  obtain ⟨c,hc',hlower⟩ := h
  obtain ⟨C,_,hbound⟩ := bound hν hS hf hu hc hd
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim := (ht.rpow_const_nhds_zero (sub_pos.mpr hl)).const_mul C
  rw [mul_zero] at hlim
  have hn : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t ≤ 1/8 ∧ C*t^(4*Δ-d) < c := by
    filter_upwards [self_mem_nhdsWithin,ht.eventually_le_const (by norm_num : (0:ℝ) < 1/8),
      hlim.eventually_lt_const hc'] with t h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃⟩
  obtain ⟨t,hfr,ht',ht'',hcost⟩ := (hlower.and_eventually hn).exists
  obtain ⟨i,hlo,hhi,hs,hN⟩ := (hfr.and_eventually (hbound t ht' ht'')).exists
  have hh := annulus 0 0 (b := betaChi) ⟨betaChi_pos.le,le_rfl⟩ ht' ht'' hs hN
  rw [Ring.Lattice.state_critical] at hh
  have hh' := mul_lt_mul_of_pos_right hcost (Real.rpow_pos_of_pos ht' d)
  rw [mul_assoc,← Real.rpow_add ht',sub_add_cancel] at hh'
  exact hh'.not_ge (hlo.trans (hh.trans hhi))

theorem Sources.exponent (h : Sources u d) (ht : Current.BoundedTwist)
    (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hf : f ≠ 0) (hu : StrictMono u)
    (hc : Tendsto (fun i => law ν S (probeUnit ν S f)
      (reciprocal (u i) (hp i))) atTop (𝓝 Q))
    (hd : Bond.Detected Q Δ e) : 4*Δ ≤ d :=
  (h.lower ht).exponent hν hS hf hu hc hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Fourth
