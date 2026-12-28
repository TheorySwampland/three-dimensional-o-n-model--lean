module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Relative.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Relative.Probe

/-! The upper relative power of temperature/unit.md (3), including
the full numerical gap from four-point crossing. The two radii need
not belong to any common magnetic subsequence. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical Filter MeasureTheory
open NonGaussian (betaChi)
open NonGaussian.Threshold (axial axial_pos)

variable {ν : State} {S : LatticeFamily} {hS : IsRawField S} {f : RealTest}

theorem Recovers.four_axial (h : Recovers ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ r R : ℕ, 0 < r → r ≤ R →
      Unit.p ν r / Unit.p ν R ≤ C * ((r : ℝ) / R) ^ (1/1000 : ℝ) *
        (axial ν r / axial ν R) ^ 2 := by
  obtain ⟨C,hC,hb⟩ := h.four_bound hν hf
  refine ⟨C,hC,fun r R hr hR => ?_⟩
  have hx : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hy : 0 < (R : ℝ) := Nat.cast_pos.mpr (hr.trans_le hR)
  have hp := Unit.p_pos hν r
  have hp' := Unit.p_pos hν R
  have hg := axial_pos hν R
  have hh := hb r R hr hR
  rw [four,four] at hh
  rw [Real.div_rpow hx.le hy.le,div_pow]
  field_simp at hh ⊢
  linarith only [hh]

/-- The positive magnetic unit agrees with the ordinary probe standard
deviation on the tail. This version also controls the initial segment. -/
theorem Recovers.four_magnetic (h : Recovers ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ r R : ℕ, 0 < r → r ≤ R →
      Unit.p ν r / Unit.p ν R ≤ C * ((r : ℝ) / R) ^ (1/1000 : ℝ) *
        (b ν S f r / b ν S f R) ^ 4 := by
  obtain ⟨C,hC,hb⟩ := h.four_axial hν hf
  obtain ⟨A,hA,ha⟩ := h.b_ratio hν hf
  refine ⟨C*A^2,by positivity,fun r R hr hR => ?_⟩
  have hh := pow_le_pow_left₀ (div_pos (axial_pos hν _) (axial_pos hν _)).le (ha r R) 2
  exact ((hb r R hr hR).trans (mul_le_mul_of_nonneg_left hh (by positivity))).trans_eq (by ring)

/-- Both denominators here are the unmodified raw standard deviations. -/
theorem Recovers.four_probe (h : Recovers ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r in atTop, ∀ (hr : 0 < r) (R : ℕ) (hR : r ≤ R),
      Unit.p ν r / Unit.p ν R ≤ C * ((r : ℝ) / R) ^ (1/1000 : ℝ) *
        (probeNorm ν S f (reciprocal r hr) /
          probeNorm ν S f (reciprocal R (hr.trans_le hR))) ^ 4 := by
  obtain ⟨C,hC,hb⟩ := h.four_magnetic hν hf
  obtain ⟨N,hN⟩ := eventually_atTop.mp (b_eq hν hS hf)
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop N] with r hn hr R hR
  rw [← hN _ hn hr, ← hN _ (hn.trans hR) (hr.trans_le hR)]
  exact hb r R hr hR

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
