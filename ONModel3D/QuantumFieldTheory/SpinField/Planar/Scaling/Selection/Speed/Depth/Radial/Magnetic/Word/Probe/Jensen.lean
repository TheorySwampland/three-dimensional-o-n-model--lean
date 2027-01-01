module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Coefficient
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.Mul

/-! Moment contraction for a possibly singular conditional readout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Probe

open Finset WordJet PowerSeries
open scoped Classical

variable {Ω I : Type} [Fintype Ω] [Fintype I]
    {q : Ω → ℝ} {v g : I → ℝ} {F : Ω → I → ℝ} {a : Ω → ℝ}
    {d k : ℕ} {M : ℝ}

theorem jensen (hq : ∀ x, 0 ≤ q x) (hv : ∑ x, q x = 1) (a : Ω → ℝ) (d : ℕ) :
    |∑ x, q x * a x|^d ≤ ∑ x, q x * |a x|^d := by
  have h := (convexOn_pow (𝕜 := ℝ) d).map_sum_le (fun x _ => hq x) hv
    (fun x _ => abs_nonneg (a x))
  simp only [smul_eq_mul] at h
  refine (pow_le_pow_left₀ (abs_nonneg _) ?_ d).trans h
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact sum_le_sum fun x _ => by rw [abs_mul,abs_of_nonneg (hq x)]

theorem average (hq : ∀ x, 0 ≤ q x) {b c : ℝ} (hb : ∑ x, q x = b)
    (hc : ∑ x, q x * a x = b*c) (d : ℕ) :
    b * |c|^d ≤ ∑ x, q x * |a x|^d := by
  have hn := (sum_nonneg (s := univ) (fun x _ => hq x)).trans_eq hb
  rcases hn.eq_or_lt with h|h
  · rw [← h,zero_mul]
    exact sum_nonneg fun x _ => mul_nonneg (hq x) (by positivity)
  have hm : ∑ x, b⁻¹ * q x = 1 := by rw [← mul_sum,hb,inv_mul_cancel₀ h.ne']
  have ht := jensen (fun x => mul_nonneg (inv_nonneg.mpr h.le) (hq x)) hm a d
  simp only [mul_assoc,← mul_sum,hc,inv_mul_cancel_left₀ h.ne'] at ht
  exact (le_inv_mul_iff₀ h).mp ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Probe
end
