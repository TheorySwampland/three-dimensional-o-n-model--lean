module

public import ONModel3D.StatisticalMechanics.Cylinder.Green.Scale
import Mathlib.Tactic

/-! Two positive integer half-times give consecutive arcs on the circle
of period M. Their Fock decay factors multiply to the full-period one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Green

open MeasureTheory Real
open Complex (I)

variable {s x ω : ℝ} {r R M : ℕ}

theorem period_eq (hM : r+R = 2*M) : (r:ℝ)/2 + (R:ℝ)/2 = M := by
  have he : (r:ℝ)+R = 2*M := by exact_mod_cast hM
  linarith only [he]

theorem period_pos (hr : 0 < r) (hM : r+R = 2*M) : (0:ℝ) < M :=
  Nat.cast_pos.mpr (by omega)

theorem half_mem (hR : 0 < R) (hM : r+R = 2*M) :
    (r:ℝ)/2 ∈ Set.Ico (0:ℝ) (M:ℝ) :=
  ⟨by positivity,by linarith only [period_eq hM, Nat.cast_pos (α := ℝ) |>.mpr hR]⟩

theorem decay_mul (hM : r+R = 2*M) (ω : ℝ) :
    decay r ω * decay R ω = Real.exp (-((M:ℝ)*ω)) := by
  rw [decay,decay,← Real.exp_add]
  congr 1
  rw [← period_eq hM]
  ring

theorem cross (hr : 0 < r) (hR : 0 < R) (hM : r+R = 2*M) (hω : 0 < ω) :
    HasSum (fun j : ℤ => Real.cos (2*π*j*((r:ℝ)/2)/M) / ((2*π*j/M)^2 + ω^2) / M)
      ((decay r ω + decay R ω) / (2*ω*(1 - decay r ω * decay R ω))) := by
  have h := time (period_pos hr hM) (half_mem hR hM) hω
  rw [show (M:ℝ) - r/2 = R/2 by linarith only [period_eq hM],
    div_mul_eq_mul_div, div_mul_eq_mul_div, ← decay_mul hM] at h
  exact h

theorem variance (hr : 0 < r) (hR : 0 < R) (hM : r+R = 2*M) (hω : 0 < ω) :
    HasSum (fun j : ℤ => 1 / ((2*π*j/M)^2 + ω^2) / M)
      ((1 + decay r ω * decay R ω) / (2*ω*(1 - decay r ω * decay R ω))) := by
  have hm := (half_pos (Nat.cast_pos (α := ℝ) |>.mpr hr)).trans (half_mem hR hM).2
  have h := time hm (Set.left_mem_Ico.mpr hm) hω
  rw [decay_mul hM]
  simpa only [mul_zero, zero_mul, zero_div, Real.cos_zero, neg_zero, Real.exp_zero, sub_zero] using h

theorem difference (hr : 0 < r) (hR : 0 < R) (hM : r+R = 2*M) :
    HasSum (fun j : ℤ => (2 - 2 * Real.cos (2*π*j*((r:ℝ)/2)/M)) / (2*π*j/M)^2 / M)
      ((r:ℝ)*R/(4*M)) := by
  have h := increment (period_pos hr hM) (Set.Ico_subset_Icc_self (half_mem hR hM))
  rw [show (M:ℝ) - r/2 = R/2 by linarith only [period_eq hM]] at h
  convert h using 1
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Green
end
