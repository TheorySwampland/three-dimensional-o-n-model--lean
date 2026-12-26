module

public import ONModel3D.StatisticalMechanics.Cylinder.Rotor.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A scalar integrating factor removes the full Casimir contribution.
It is bounded by one throughout the interpolation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Rotor

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Topology InnerProductSpace

variable {N d L : ℕ+} {R : Action N d} {r : ℕ} {ρ c C B ε : ℝ}

open scoped NNReal

variable {v : ℝ≥0} {K t : ℝ}

def weight (L : ℕ+) (v : ℝ≥0) (c t : ℝ) : ℝ :=
  Real.exp ((t^2-1) * ((v:ℝ) * (c/L.val)) / 2)

theorem weight_nonneg (L : ℕ+) (v : ℝ≥0) (c t : ℝ) : 0 ≤ weight L v c t :=
  (Real.exp_pos _).le

theorem weight_le (L : ℕ+) (v : ℝ≥0) (hc : 0 ≤ c) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    weight L v c t ≤ 1 := by
  unfold weight
  rw [Real.exp_le_one_iff]
  have he : t ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ ht.1 ht.2 2
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he)
    (by positivity)) zero_le_two

theorem weight_deriv (L : ℕ+) (v : ℝ≥0) (c t : ℝ) :
    HasDerivAt (weight L v c) (weight L v c t * (((v:ℝ)*t) * (c/L.val))) t := by
  have h := (((((hasDerivAt_id' t).pow 2).sub_const 1).mul_const
    ((v:ℝ) * (c/L.val))).div_const 2).exp
  refine h.congr_deriv ?_
  simp only [weight, Pi.pow_apply]
  push_cast
  ring

def curve (R : Action N d) (L : ℕ+) (v : ℝ≥0) (c : ℝ) (x : Carrier d) (t : ℝ) :=
  weight L v c t • product R L v (order N) t x

theorem curve_deriv {D : Op d} (hd : HasDerivAt (product R L v (order N)) D t)
    (c : ℝ) (x : Carrier d) :
    HasDerivAt (curve R L v c x)
      (weight L v c t • (D x + (((v:ℝ)*t) * (c/L.val)) • product R L v (order N) t x)) t := by
  let T : Op d →L[ℝ] Carrier d :=
    (ContinuousLinearMap.apply ℂ (Carrier d) x).restrictScalars ℝ
  have hh : HasDerivAt (fun t => product R L v (order N) t x) (D x) t :=
    T.hasFDerivAt.comp_hasDerivAt t hd
  refine ((weight_deriv L v c t).fun_smul hh).congr_deriv ?_
  rw [smul_add, smul_smul]

theorem vector_error (a b : ℝ) (D P S : Op d) (x : Carrier d) :
    D x + (a*b) • P x =
      (D - a • (P * S)) x + a • P (S x + b • x) := by
  rw [map_add, ContinuousLinearMap.map_smul_of_tower, smul_add, smul_smul]
  change D x + (a*b) • P x = D x - a • P (S x) + (a • P (S x) + (a*b) • P x)
  abel

theorem error_le {D P S : Op d} {x : Carrier d} {a b e z : ℝ}
    (ha : 0 ≤ a) (hp : ‖P‖ ≤ 1)
    (hd : ‖D - a • (P * S)‖ ≤ e) (hs : ‖S x + b • x‖ ≤ z * ‖x‖) :
    ‖D x + (a*b) • P x‖ ≤ (e + a*z) * ‖x‖ := by
  rw [vector_error, add_mul, mul_assoc]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
  refine mul_le_mul_of_nonneg_left ?_ ha
  exact (P.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hp).trans hs)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Rotor
end
