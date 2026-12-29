module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Spectrum.Trace
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring

/-! # Removing fixed dimension factors from trace moment bounds -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess

open Filter Matrix
open scoped Topology ComplexOrder Matrix.Norms.L2Operator

private theorem le_of_power_bound {z w C : ℝ} (hw : 0 ≤ w)
    (h : ∀ a : ℕ, 0 < a → z^a ≤ C*w^a) : z ≤ w := by
  by_contra! hzw
  have hz : 0 < z := hw.trans_lt hzw
  have hratio : w/z < 1 := (div_lt_one hz).mpr hzw
  have hlim : Tendsto (fun a : ℕ => C*(w/z)^a) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hw hz.le) hratio).const_mul C
  have hb : ∀ᶠ a : ℕ in atTop, (1 : ℝ) ≤ C*(w/z)^a := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with a ha
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hz a), one_mul]
    exact h a ha
  exact (not_le_of_gt zero_lt_one) (le_of_tendsto_of_tendsto tendsto_const_nhds hlim hb)

private theorem norm_trace_pos {I : Type*} [Fintype I] {A : Matrix I I ℂ} (hA : A.PosSemidef) :
    ‖A.trace‖ = A.trace.re := by
  simpa only [Complex.ofReal_re] using congrArg Complex.re (Complex.norm_of_nonneg' hA.trace_nonneg)

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Trace moment bounds at every positive degree give the chessboard
operator norm bound after removing the fixed dimension factor. -/
theorem trace_limit (X : Matrix I I ℂ) (H : Matrix J J ℂ) (A : Matrix I I ℂ)
    (hH : H.PosSemidef) (hA : A.PosSemidef) (D r : ℕ)
    (h : let s := 2*r
      ∀ a : ℕ, 0 < a → ‖((Xᴴ*X)^a).trace‖^(s*s) ≤
        ‖(H^a).trace‖^(r*r) * ‖(A^(2*D*a)).trace‖^(s*s-1)) :
    let s := 2*r
    ‖X‖^(2*(s*s)) ≤ ‖H.trace‖^(r*r) * ‖A‖^(2*D*(s*s-1)) := by
  let s := 2*r
  let p := s*s
  let q := r*r
  let k := 2*D
  let C : ℝ := (Fintype.card I : ℝ)^(p-1)
  let z : ℝ := ‖X‖^(2*p)
  let w : ℝ := ‖H.trace‖^q * ‖A‖^(k*(p-1))
  change ∀ a : ℕ, 0 < a → ‖((Xᴴ*X)^a).trace‖^p ≤
    ‖(H^a).trace‖^q * ‖(A^(k*a)).trace‖^(p-1) at h
  change z ≤ w
  refine le_of_power_bound (C := C) (mul_nonneg (pow_nonneg (norm_nonneg _) _)
    (pow_nonneg (norm_nonneg _) _)) fun a ha => ?_
  have hX : ‖Xᴴ*X‖ = ‖X‖^2 := by
    change ‖star X * X‖ = ‖X‖^2
    rw [CStarRing.norm_star_mul_self, pow_two]
  have hg : ‖X‖^(2*a) ≤ ‖((Xᴴ*X)^a).trace‖ := by
    have hG := posSemidef_conjTranspose_mul_self X
    have ht := Spectrum.trace_pow_lower hG ha
    rw [hX, ← pow_mul] at ht
    exact ht.trans_eq (norm_trace_pos (hG.pow a)).symm
  have hHa : ‖(H^a).trace‖ ≤ ‖H.trace‖^a := by
    rw [norm_trace_pos (hH.pow a), norm_trace_pos hH]
    simpa only [pow_one] using Spectrum.trace_power_le hH Nat.zero_lt_one ha
  have hAa : ‖(A^(k*a)).trace‖ ≤ (Fintype.card I : ℝ) * ‖A‖^(k*a) := by
    rw [norm_trace_pos (hA.pow (k*a))]
    exact Spectrum.trace_pow_upper hA _
  calc
    z^a = (‖X‖^(2*a))^p := by
      dsimp only [z]
      rw [← pow_mul, ← pow_mul, Nat.mul_right_comm 2 p a]
    _ ≤ ‖((Xᴴ*X)^a).trace‖^p := pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) hg _
    _ ≤ ‖(H^a).trace‖^q * ‖(A^(k*a)).trace‖^(p-1) := h a ha
    _ ≤ (‖H.trace‖^a)^q * ((Fintype.card I : ℝ)*‖A‖^(k*a))^(p-1) :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hHa _) (pow_le_pow_left₀ (norm_nonneg _) hAa _)
        (pow_nonneg (norm_nonneg _) _) (pow_nonneg (pow_nonneg (norm_nonneg _) _) _)
    _ = C*w^a := by
      simp only [C, w, mul_pow, ← pow_mul]
      rw [Nat.mul_comm a q, Nat.mul_right_comm k a (p-1)]
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess
end
