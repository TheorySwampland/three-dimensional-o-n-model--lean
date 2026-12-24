module

public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Ginibre
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Table
import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Variation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! The relative increase of a circle system under imaginary angles grows
with every coupling, the pressure version of the comparison of phases. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab

open MeasureTheory PhaseDiagram FixedCenter.Large.Plane
open PhaseDiagram.Infrared (hasDerivAt_integral_compact)

variable {I E : Type} [Fintype I] [Fintype E]


omit [Fintype I] in
theorem hasDerivAt_tableWeight (q : E → XY.Charge I) (A d a : E → ℝ) (t : ℝ) (x : I → Circle) :
    HasDerivAt (fun s : ℝ => (tableWeight q (fun e => A e + s * d e) a x).re)
      (((∑ e, (d e : ℂ) * shifted (q e) (a e) x) *
        tableWeight q (fun e => A e + t * d e) a x).re) t := by
  have h1 (e : E) : HasDerivAt (fun s : ℝ => ((A e + s * d e : ℝ) : ℂ) * shifted (q e) (a e) x)
      ((d e : ℂ) * shifted (q e) (a e) x) t := by
    have h := (((hasDerivAt_id t).mul_const (d e)).const_add (A e)).ofReal_comp
    simp only [id_eq, one_mul] at h
    exact h.mul_const _
  have h2 : HasDerivAt (fun s : ℝ => tableWeight q (fun e => A e + s * d e) a x)
      ((∑ e, (d e : ℂ) * shifted (q e) (a e) x) *
        tableWeight q (fun e => A e + t * d e) a x) t := by
    refine (HasDerivAt.fun_sum fun e _ => h1 e).cexp.congr_deriv ?_
    rw [mul_comm]
    rfl
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h2

/-- The derivative of the twisted integral along a line of couplings. -/
theorem hasDerivAt_table (q : E → XY.Charge I) (A d a : E → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (tablePartition q (fun e => A e + s * d e) a).re)
      (∑ e, d e * (∫ x, shifted (q e) (a e) x *
        tableWeight q (fun e => A e + t * d e) a x ∂XY.product I).re) t := by
  have cs (e : E) : Continuous (shifted (q e) (a e)) :=
    (continuous_shifted (q e)).comp (continuous_const.prodMk continuous_id)
  have hc : Continuous (fun p : ℝ × (I → Circle) =>
      ((∑ e, (d e : ℂ) * shifted (q e) (a e) p.2) *
        tableWeight q (fun e => A e + p.1 * d e) a p.2).re) := by
    unfold tableWeight
    have := fun e => (cs e).comp (continuous_snd (X := ℝ) (Y := I → Circle))
    simp only [Function.comp_def] at this
    fun_prop
  have h := hasDerivAt_integral_compact (μ := XY.product I)
    (fun s x => (tableWeight q (fun e => A e + s * d e) a x).re)
    (fun s x => ((∑ e, (d e : ℂ) * shifted (q e) (a e) x) *
      tableWeight q (fun e => A e + s * d e) a x).re)
    (fun s => Complex.continuous_re.comp (continuous_tableWeight q _ a)) hc
    (fun s x => hasDerivAt_tableWeight q A d a s x) t
  simp only [← re_tablePartition] at h
  refine h.congr_deriv ?_
  have hi (e : E) : Integrable (fun x => shifted (q e) (a e) x *
      tableWeight q (fun e => A e + t * d e) a x) (XY.product I) :=
    ((cs e).mul (continuous_tableWeight q _ a)).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [Finset.sum_mul, Complex.re_sum, mul_assoc, Complex.re_ofReal_mul]
  have hj (e : E) : Integrable (fun x => d e * (shifted (q e) (a e) x *
      tableWeight q (fun e => A e + t * d e) a x).re) (XY.product I) := (hi e).re.const_mul (d e)
  rw [integral_finsetSum _ fun e _ => hj e]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [integral_const_mul]
  exact congrArg _ (integral_re (hi e))

/-- The quotient of the twisted and the ordinary integral increases with the couplings. -/
theorem table_ratio_mono (q : E → XY.Charge I) {A B : E → ℝ} (hA : ∀ e, 0 ≤ A e)
    (hAB : ∀ e, A e ≤ B e) (a : E → ℝ) :
    (tablePartition q A a).re / XY.partition q A 1 ≤
      (tablePartition q B a).re / XY.partition q B 1 := by
  let d (e : E) := B e - A e
  let L (t : ℝ) (e : E) := A e + t * d e
  let F (t : ℝ) := (tablePartition q (L t) a).re
  let G (t : ℝ) := (tablePartition q (L t) 0).re
  have hG (t : ℝ) : G t = XY.partition q (L t) 1 := by
    simp only [G, tablePartition_zero, Complex.ofReal_re]
  have hGp (t : ℝ) : 0 < G t := by
    rw [hG]
    exact XY.partition_pos _ _ _
  have dF := hasDerivAt_table q A d a
  have dG := hasDerivAt_table q A d 0
  have hd (t : ℝ) := (dF t).fun_div (dG t) (hGp t).ne'
  have hm : MonotoneOn (fun t => F t / G t) (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    have hL (e : E) : 0 ≤ L t e :=
      add_nonneg (hA e) (mul_nonneg ht.1.le (sub_nonneg.mpr (hAB e)))
    refine (div_nonneg ?_ (sq_nonneg _)).trans_eq (hd t).deriv.symm
    rw [sub_nonneg, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun e _ => ?_
    have h := shifted_association q hL a (q e) (a e)
    rw [← hG t] at h
    have h' := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (hAB e))
    simp only [Pi.zero_apply]
    change F t * (d e * _) ≤ d e * _ * G t
    calc
      _ = d e * (F t * (∫ x, shifted (q e) 0 x * tableWeight q (L t) 0 x ∂XY.product I).re) := by
        ring
      _ ≤ _ := h'
      _ = _ := by ring
  have h := hm (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  have h0 : L 0 = A := by
    funext e
    simp [L]
  have h1 : L 1 = B := by
    funext e
    simp [L, d]
  simpa only [F, hG, h0, h1] using h

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab
end
