module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Push.Coordinate

/-! Elementary bounds for the displacement of a lifted projection and for the contraction factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Push

open Finset MeasureTheory Real
open Four.Stream (Graph)
open Moderate.Coupling (Distinct)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open PhaseDiagram
open LeeYang (prior)
open scoped ENNReal NNReal ComplexConjugate Topology

variable {N : ℕ+} {a b c d : Fin N} {δ C : ℝ}

theorem fst_sub_le (a b : Fin N) (p q : Spin N) :
    |p.val a - q.val a| ≤ ‖coord a b p - coord a b q‖ := by
  simpa [coord] using Complex.abs_re_le_norm (coord a b p - coord a b q)

theorem snd_sub_le (a b : Fin N) (p q : Spin N) :
    |p.val b - q.val b| ≤ ‖coord a b p - coord a b q‖ := by
  simpa [coord] using Complex.abs_im_le_norm (coord a b p - coord a b q)

theorem factor_sub (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hC : 1 ≤ C) (hsmall : δ*C^2 ≤ 1) :
    |√(1-δ) - 1| ≤ 1/C := by
  have hc := zero_lt_one.trans_le hC
  have he : δ ≤ 1/C := (le_div_iff₀ hc).mpr <|
    (mul_le_mul_of_nonneg_left (le_self_pow₀ hC (by decide : 2 ≠ 0)) hδ.le).trans hsmall
  have hh : √(1-δ) ≤ 1 := sqrt_le_one.mpr (sub_le_self _ hδ.le)
  have h : 1-δ ≤ √(1-δ) := by
    simpa only [← sq, Real.sq_sqrt (by linarith : 0 ≤ 1-δ)] using
      (mul_le_of_le_one_right (sqrt_nonneg (1-δ)) hh)
  rw [abs_of_nonpos (sub_nonpos.mpr hh)]
  linarith only [he,h]

variable (hd : Distinct a b c d)

variable (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
include hδ hδ'

variable (hC : 1 ≤ C) (hsmall : δ*C^2 ≤ 1)
include hC hsmall

theorem first_small (neg : Bool) (q : Spin N) (hr : ‖coord a b q‖ ≤ 1/C) :
    ‖coord a b (bump hd δ neg q)‖ ≤ 2/C := by
  have hc := zero_lt_one.trans_le hC
  have he : δ ≤ 1/C^2 := (le_div_iff₀ (sq_pos_of_pos hc)).mpr hsmall
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2/C)]
  refine (first_bounds hd hδ hδ' neg q).2.trans
    ((add_le_add he (pow_le_pow_left₀ (norm_nonneg _) hr 2)).trans ?_)
  rw [div_pow, one_pow, ← add_div, div_pow]
  exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)

theorem first_sub (neg : Bool) (q : Spin N) (hr : ‖coord a b q‖ ≤ 1/C) :
    ‖coord a b (bump hd δ neg q) - coord a b q‖ ≤ 4/C := by
  refine (norm_sub_le _ _).trans ((add_le_add (first_small hd hδ hδ' hC hsmall neg q hr) hr).trans ?_)
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by norm_num) (zero_le_one.trans hC)

theorem second_sub (neg : Bool) (q : Spin N) :
    ‖coord c d (bump hd δ neg q) - coord c d q‖ ≤ 4/C := by
  rw [coord_second hd hδ hδ', ← sub_one_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Trace.norm_coord_le hd.cd q)).trans
    ((factor_sub hδ hδ' hC hsmall).trans
      (div_le_div_of_nonneg_right (by norm_num) (zero_le_one.trans hC)))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Push
end
