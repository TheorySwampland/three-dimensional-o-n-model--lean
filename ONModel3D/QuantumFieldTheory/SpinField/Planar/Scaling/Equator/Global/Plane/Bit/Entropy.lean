module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Record
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A binary reduction has small entropy when the two rows of its
square-root amplitude are close. The estimate uses the determinant,
so the constant is independent of the size of the complementary region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Bit

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy Matrix

variable {d x : ℝ} {A : Matrix (Fin 2) (Fin 2) ℝ}

theorem scalar (hx : 0 ≤ x) (hu : x ≤ 1) (hd : 0 ≤ d)
    (h : x*(1-x) ≤ d^2) : -(x*log x) ≤ 2*d := by
  rcases hx.eq_or_lt with rfl|hx
  · simpa using mul_nonneg zero_le_two hd
  have hy := sqrt_pos.mpr hx
  have hs := sq_sqrt hx.le
  have ha : √x ≤ 1 := sqrt_le_one.mpr hu
  have ht : √x * log (√x) ≥ √x-1 := by
    have hh := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.mpr hy)) hy.le
    rw [log_inv,mul_sub,mul_inv_cancel₀ hy.ne',mul_one] at hh
    linarith only [hh]
  have he : √x*(1-√x) ≤ d := by
    rw [← sq_le_sq₀ (mul_nonneg hy.le (sub_nonneg.mpr ha)) hd,mul_pow,hs]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hx.le) h
    linarith only [hs,mul_le_of_le_one_right hy.le ha]
  rw [show log x = 2*log (√x) by rw [log_sqrt hx.le]; ring]
  have hm := mul_le_mul_of_nonneg_left ht hy.le
  rw [← mul_assoc,← sq,hs] at hm
  linarith only [hm,he]

theorem matrix (h : A.PosSemidef) (ht : A.trace = 1) (hd : 0 ≤ d)
    (he : A.det ≤ d^2) : UniqueCFT.Entropy.entropy A ≤ 4*d := by
  have hs := (UniqueCFT.Entropy.trace_eq h.isHermitian).symm.trans ht
  rw [Fin.sum_univ_two] at hs
  have hp : h.isHermitian.eigenvalues 0 * h.isHermitian.eigenvalues 1 ≤ d^2 := by
    simpa only [h.isHermitian.det_eq_prod_eigenvalues,Fin.prod_univ_two,
      RCLike.ofReal_real_eq_id,id_eq] using he
  have h₀ := h.eigenvalues_nonneg 0
  have h₁ := h.eigenvalues_nonneg 1
  have hx := scalar h₀ (by linarith only [hs,h₁]) hd
    (by rw [show 1 - h.isHermitian.eigenvalues 0 = h.isHermitian.eigenvalues 1 by linarith only [hs]]; exact hp)
  have hy := scalar h₁ (by linarith only [hs,h₀]) hd
    (by rw [show 1 - h.isHermitian.eigenvalues 1 = h.isHermitian.eigenvalues 0 by linarith only [hs],mul_comm]; exact hp)
  rw [entropy_eq h.isHermitian,Fin.sum_univ_two]
  linarith only [hx,hy]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Bit
end
