module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Recovery
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-! A total variation bound passes to the directional derivative
of a finite law. The signed finite-table update contracts total
variation on the exact set of sites it reads. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed

open Filter Reference
open UniqueCFT.Report (Law)
open scoped Topology Classical

theorem variation_bound {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype A]
    {T : E → Law A} {C : ℝ}
    (h : ∀ x y, (∑ a, |(T x).mass a - (T y).mass a|) ≤ C*‖y-x‖)
    (hT : ∀ a, Differentiable ℝ (fun x => (T x).mass a)) (x v : E) :
    (∑ a, |fderiv ℝ (fun y => (T y).mass a) x v|) ≤ C*‖v‖ := by
  have hd (a : A) : HasDerivAt (fun s : ℝ => (T (x+s • v)).mass a)
      (fderiv ℝ (fun y => (T y).mass a) x v) 0 :=
    ((hT a x).hasFDerivAt.hasLineDerivAt v)
  have ht (a : A) : Tendsto
      (fun s : ℝ => s⁻¹ * ((T (x+s • v)).mass a - (T x).mass a)) (𝓝[>] 0)
      (𝓝 (fderiv ℝ (fun y => (T y).mass a) x v)) := by
    simpa only [zero_add,zero_smul,add_zero,smul_eq_mul] using (hd a).tendsto_slope_zero_right
  apply le_of_tendsto (tendsto_finsetSum Finset.univ fun a _ => (ht a).abs)
  filter_upwards [show ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s from self_mem_nhdsWithin] with s hs
  have hb := h (x+s • v) x
  rw [norm_sub_rev,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hs.le] at hb
  simp only [abs_mul,abs_inv,abs_of_pos hs,← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hs.le)).trans_eq ?_
  rw [mul_left_comm s⁻¹ C,← mul_assoc s⁻¹ s,inv_mul_cancel₀ hs.ne',one_mul]

variable {A : Type*} [Fintype A] {b : ℕ}

theorem variation_advance (K : Channel b A) (q : Table A) (V : Finset Site) :
    (∑ x, |K.advance q V x|) ≤ ∑ y, |q (K.support V) y| := by
  calc
    _ ≤ ∑ x, ∑ y, |q (K.support V) y * (K.block V y).mass x| :=
      Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y, |q (K.support V) y| := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      simp only [abs_mul,abs_of_nonneg ((K.block V y).positive _).le,
        ← Finset.mul_sum,(K.block V y).total,mul_one]

theorem variation_iterate (K : Channel b A) (q : Table A) (k : ℕ) (V : Finset Site) :
    (∑ x, |(K.advance^[k] q) V x|) ≤ ∑ y, |q (K.support^[k] V) y| := by
  induction k generalizing V with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply' K.advance,Function.iterate_succ_apply K.support]
    exact (variation_advance K _ V).trans (ih (K.support V))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed
end
