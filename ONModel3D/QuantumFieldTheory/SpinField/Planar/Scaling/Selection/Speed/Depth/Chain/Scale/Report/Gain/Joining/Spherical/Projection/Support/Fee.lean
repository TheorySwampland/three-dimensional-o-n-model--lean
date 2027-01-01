module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pay an extra power of the spatial ratio on nonsingletons only.
Short registrations lose this power at the next scale. Long ones
retain enough exponential slack to pay any fixed power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

namespace Price

variable {b p d γ A C D c M : ℝ} {m n : ℕ}

def extra (b p : ℝ) (n : ℕ) := if 2 ≤ n then b^p else 1
def weight (b p A : ℝ) (n : ℕ) := exp (A*n) * extra b p n

theorem eventual (s : ℝ) (hc : 0 < c) :
    ∀ᶠ b in atTop, (b:ℝ)^s * exp (-c*b) ≤ 1 :=
  (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s c hc).eventually_le_const zero_lt_one

theorem upper (hb : 1 ≤ b) (hp : 0 ≤ p) (n : ℕ) : extra b p n ≤ b^p := by
  unfold extra
  split
  · exact le_rfl
  exact Real.one_le_rpow hb hp

theorem absorb (hb : 1 ≤ b) (hp : 0 ≤ p) (hd : d+γ ≤ p)
    (he : b^(d+γ) * exp (-c*b) ≤ 1) (ht : (m:ℝ) ≤ c*b → n ≤ 1) :
    b^(d+γ) * exp (-(m:ℝ)) * extra b p n ≤ b^p := by
  have hb' := zero_lt_one.trans_le hb
  by_cases h : (m:ℝ) ≤ c*b
  · rw [extra,ite_eq_right (show ¬ 2 ≤ n by have := ht h; omega),mul_one]
    exact (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (by simp))).trans
      (Real.rpow_le_rpow_of_exponent_le hb hd)
  have hv : exp (-(m:ℝ)) ≤ exp (-c*b) :=
    exp_le_exp.mpr (by linarith)
  have hx := (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ b^(d+γ))).trans he
  exact (mul_le_mul_of_nonneg_left (upper hb hp n) (by positivity)).trans
    (mul_le_of_le_one_left (by positivity) hx)

theorem discount (hb : 1 ≤ b) (hp : 0 ≤ p) (hd : d+γ ≤ p)
    (he : b^(d+γ) * exp (-c*b) ≤ 1) (hm : 2 ≤ m)
    (ht : (m:ℝ) ≤ c*b → n ≤ 1)
    (ha : A*n + C*m ≤ D + A*m - m) :
    weight b p A n * (b^d * exp (C*m)) ≤ exp D * b^(-γ) * weight b p A m := by
  have hb' := zero_lt_one.trans_le hb
  have hw : 0 ≤ extra b p n := by unfold extra; split <;> positivity
  have hs : b^(-γ) * b^(d+γ) = b^d := by
    rw [← Real.rpow_add hb',show -γ + (d+γ) = d by ring]
  unfold weight
  rw [show extra b p m = b^p from ite_eq_left hm]
  calc
    _ = b^d * extra b p n * exp (A*n + C*m) := by rw [exp_add]; ring
    _ ≤ b^d * extra b p n * exp (D + A*m - m) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr ha) (by positivity)
    _ = exp D * b^(-γ) * exp (A*m) * (b^(d+γ) * exp (-(m:ℝ)) * extra b p n) := by
      rw [sub_eq_add_neg,exp_add,exp_add,← hs]
      ring
    _ ≤ _ := by
      rw [← mul_assoc (exp D * b^(-γ)) (exp (A*m)) (b^p)]
      exact mul_le_mul_of_nonneg_left (absorb hb hp hd he ht) (by positivity)

end Price

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
