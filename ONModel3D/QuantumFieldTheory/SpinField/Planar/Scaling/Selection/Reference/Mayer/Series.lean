module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Mayer.Product
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Absolute convergence in the finite support expansion. The same
bounds hold for complex activities on a whole parameter ball. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Mayer

open Finset Filter Gas
open scoped Classical Topology

variable {I : Type*} {r : I → ℝ} {s : Finset I} {f : Finset I → ℂ}

theorem mass_tendsto {u : ℕ → Finset I → ℂ}
    (h : ∀ t ⊆ s, Tendsto (fun n => u n t) atTop (𝓝 (f t))) :
    Tendsto (fun n => mass r s (u n)) atTop (𝓝 (mass r s f)) := by
  unfold mass difference
  refine tendsto_finsetSum _ fun t ht => Tendsto.const_mul _ (Tendsto.norm ?_)
  exact tendsto_finsetSum _ fun v hv => Tendsto.const_mul _
    (h v ((mem_powerset.mp hv).trans (mem_powerset.mp ht)))

theorem mass_div (r : I → ℝ) (s : Finset I) (f : Finset I → ℂ) (n : ℕ) :
    mass r s (fun t => f t / n) = mass r s f / n := by
  simp only [div_eq_inv_mul, mass_const_mul, norm_inv, Complex.norm_natCast]

variable (hr : ∀ i, 1 ≤ r i)
include hr

theorem mass_series (d c : ℕ → ℕ) (f F : Finset I → ℂ) {B : ℝ}
    (h : ∀ t ⊆ s, HasSum (fun n => f t ^ d n / c n) (F t))
    (hb : ∀ N, ∑ n ∈ range N, mass r s f ^ d n / c n ≤ B) :
    mass r s F ≤ B := by
  let u (n : ℕ) (t : Finset I) := f t ^ d n / c n
  refine le_of_tendsto (mass_tendsto (r := r) (s := s) (f := F)
    (u := fun N t => ∑ n ∈ range N, u n t) (fun t ht => (h t ht).tendsto_sum_nat))
    (Eventually.of_forall fun N => ?_)
  refine (mass_sum hr s _ u).trans (le_trans ?_ (hb N))
  refine sum_le_sum fun n _ => ?_
  unfold u
  rw [mass_div]
  exact div_le_div_of_nonneg_right (mass_pow hr s f _) (Nat.cast_nonneg _)

theorem mass_exp (s : Finset I) (f : Finset I → ℂ) :
    mass r s (fun t => Complex.exp (f t)) ≤ Real.exp (mass r s f) := by
  rw [Complex.exp_eq_exp_ℂ,Real.exp_eq_exp_ℝ]
  refine mass_series hr id Nat.factorial f _ (fun t _ =>
    NormedSpace.expSeries_div_hasSum_exp (f t)) fun N => ?_
  have h := NormedSpace.expSeries_div_hasSum_exp (mass r s f)
  exact (h.summable.sum_le_tsum _ (fun n _ =>
    div_nonneg (pow_nonneg (nonneg hr s f) _) (Nat.cast_nonneg _))).trans_eq h.tsum_eq

omit hr in
private theorem geometric {m : ℝ} (hm : 0 ≤ m) (hu : m ≤ 1 / 2) (N : ℕ) :
    ∑ n ∈ range N, m^(n+1) ≤ 2*m := by
  induction N with
  | zero => simpa using mul_nonneg zero_le_two hm
  | succ N ih =>
    rw [sum_range_succ']
    simp only [pow_succ _ (_ + 1), ← sum_mul, Nat.zero_add, pow_one]
    nlinarith only [mul_le_mul_of_nonneg_right ih hm,mul_le_mul_of_nonneg_right hu hm]

theorem mass_log (h : mass r s f ≤ 1 / 2) :
    mass r s (fun t => Complex.log (1 + f t)) ≤ 2 * mass r s f := by
  have hn : mass r s (fun t => -f t) = mass r s f := mass_neg _ _ _
  rw [← mass_neg]
  refine mass_series hr (· + 1) (· + 1) (fun t => -f t) _ ?_ ?_
  · intro t ht
    have he := ((eval hr (f := f) ht).trans h).trans_lt one_half_lt_one
    have hz := Complex.hasSum_taylorSeries_neg_log' (z := -f t) (by rwa [norm_neg])
    simpa only [sub_neg_eq_add,Nat.cast_add,Nat.cast_one] using hz
  · intro N
    rw [hn]
    refine le_trans ?_ (geometric (nonneg hr s f) h N)
    exact sum_le_sum fun n _ => div_le_self (pow_nonneg (nonneg hr s f) _)
      (by exact_mod_cast Nat.succ_pos n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Mayer
