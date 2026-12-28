module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Geometric.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Branch.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Branch.Bound
public import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! Recover a coefficient of a homogeneous layer from a ball about
any center. The terms of maximal total degree have the same coefficients
after translation. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Geometric

open Polynomial Selection.Branch
open UniqueCFT.Rigidity.Arc (Jet)

variable {β : Type} [Fintype β]

theorem layer_bound (p : MvPowerSeries β ℂ) (d : β →₀ ℕ) {r B : ℝ}
    (hr : 0 < r) (hB : 0 ≤ B) (a : β → ℂ)
    (h : ∀ y ∈ Metric.ball a r, ‖PowerSeries.coeff d.degree (line y p)‖ ≤ B) :
    ‖MvPowerSeries.coeff d p‖ * (r/2)^d.degree ≤ B := by
  classical
  let s := Jet.box β d.degree
  let b : ℂ := (r/2 : ℝ)
  let c (e : β →₀ ℕ) := if d.degree = e.degree then MvPowerSeries.coeff e p else 0
  let q (i : β) := C (a i) + C b * X
  let f (e : β →₀ ℕ) (i : β) := q i ^ e i
  have hb : ‖b‖ = r/2 := by rw [show b = ((r/2 : ℝ) : ℂ) from rfl,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (half_pos hr)]
  have ht (z : β → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
      ‖∑ e ∈ s, c e * ∏ i, (f e i).eval (z i)‖ ≤ B := by
    let y (i : β) := a i + b * z i
    have hy : y ∈ Metric.ball a r := by
      rw [Metric.mem_ball,dist_eq_norm,pi_norm_lt_iff hr]
      intro i
      change ‖a i + b * z i - a i‖ < r
      rw [add_sub_cancel_left,norm_mul,hz,mul_one,hb]
      exact half_lt_self hr
    have hl := h y hy
    rw [line_coeff,layer,map_sum] at hl
    refine le_of_eq_of_le (congrArg norm (Finset.sum_congr rfl ?_)) hl
    intro e _
    rw [MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp only [f,q,eval_pow,eval_add,eval_C,eval_mul,eval_X]
    rfl
  have hq (i) : (q i).natDegree ≤ 1 := by
    unfold q
    rw [natDegree_C_add]
    exact (natDegree_C_mul_le _ _).trans_eq natDegree_X
  have he (i) : (f d i).coeff (d i) = b^(d i) := by
    have hs := coeff_pow_of_natDegree_le (m := d i) (hq i)
    simpa [q,f,coeff_C_mul_X] using hs
  have hl := product_bound s c f d hB ht
  have hd : d ∈ s := Finset.mem_Iic.mpr fun i => Finsupp.le_degree i d
  rw [Finset.sum_eq_single_of_mem d hd] at hl
  · have hc : c d = MvPowerSeries.coeff d p := ite_eq_left rfl
    simp only [he,hc,Finset.prod_pow_eq_pow_sum,norm_mul,norm_pow,hb] at hl
    rw [Finsupp.degree_eq_sum]
    exact hl
  intro e _ hne
  by_cases hdeg : d.degree = e.degree
  · have hn : ¬ ∀ i, d i ≤ e i := by
      intro hle
      exact (Finsupp.degree_strictMono (lt_of_le_of_ne (show d ≤ e from hle) hne.symm)).ne hdeg
    obtain ⟨i,hi⟩ := not_forall.mp hn
    have hlt := (natDegree_pow_le_of_le (e i) (hq i)).trans_lt (by
      rw [mul_one]
      exact lt_of_not_ge hi)
    have h0 : (f e i).coeff (d i) = 0 := coeff_eq_zero_of_natDegree_lt hlt
    rw [Finset.prod_eq_zero (Finset.mem_univ i) h0,mul_zero]
  rw [show c e = 0 from ite_eq_right hdeg,zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Geometric
