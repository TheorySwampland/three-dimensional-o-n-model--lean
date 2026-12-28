module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit.Power
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Growth of the temperature denominator on all integer lengths.
Only the upper bound on cluster dimensions is needed for divergence.
The exponent of the dose may still vary between cluster laws. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit

open Critical Filter MeasureTheory
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {f : RealTest} {s : Set ℝ}

theorem OnClusters.T_lower (h : OnClusters ν S f s)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hs : ∀ e ∈ s, e < 11/4) :
    ∃ y c : ℝ, 1/4 < y ∧ 0 < c ∧ ∀ n : ℕ, 0 < n → c * (n : ℝ) ^ y ≤ T ν n := by
  obtain ⟨d,c,_,hd,hc,hp⟩ := h.lower_power hν hS hf hs
  refine ⟨3 - d, c * p ν 1, by linarith only [hd], mul_pos hc (p_pos hν _), fun n hn => ?_⟩
  have h0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hb := mul_le_mul_of_nonneg_left (hp 1 n zero_lt_one hn) (pow_nonneg h0.le 3)
  rw [Nat.cast_one, one_div, Real.inv_rpow h0.le] at hb
  rw [Real.rpow_sub h0, Real.rpow_ofNat]
  exact le_trans (by ring_nf; exact le_rfl) hb

/-- The same lower power holds at every sufficiently large integer. -/
theorem OnClusters.tendsto_T (h : OnClusters ν S f s)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hs : ∀ e ∈ s, e < 11/4) : Tendsto (T ν) atTop atTop := by
  obtain ⟨y,c,hy,hc,hb⟩ := h.T_lower hν hS hf hs
  have ht := (tendsto_rpow_atTop ((by norm_num : (0:ℝ) < 1/4).trans hy)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  exact tendsto_atTop_mono' atTop ((eventually_gt_atTop 0).mono hb)
    (ht.const_mul_atTop hc)

theorem tendsto_T (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (h : OnClusters ν S f (Set.Iio (11/4))) : Tendsto (T ν) atTop atTop :=
  h.tendsto_T hν hS hf fun _ he => he

/-- The first two-sided sliding estimate of temperature/unit.md (3),
including the finite starting segment. -/
theorem relative_power (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (h : OnClusters ν S f (Set.Ioo 1 (11/4))) :
    ∃ d₁ d₀ c C : ℝ, 1 < d₁ ∧ d₁ < d₀ ∧ d₀ < 11/4 ∧ 0 < c ∧ 0 < C ∧
      ∀ r R : ℕ, 0 < r → r ≤ R →
        c * ((r : ℝ) / R) ^ d₀ * p ν r ≤ p ν R ∧
        p ν R ≤ C * ((r : ℝ) / R) ^ d₁ * p ν r := by
  obtain ⟨d₀,c,hd₀,hd,hc,hl⟩ := h.lower_power hν hS hf (fun _ he => he.2)
  obtain ⟨d₁,C,hd₁,hle,hC,hu⟩ := h.upper_power hν hS hf (fun _ he => he.1) hd₀
  exact ⟨d₁,d₀,c,C,hd₁,hle,hd,hc,hC,fun r R hr hR => ⟨hl r R hr hR, hu r R hr hR⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit
