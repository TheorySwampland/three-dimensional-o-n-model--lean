module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

/-! The positive square root of a moving two-point reference tends
to one through every degree at which its square does. Work only in
the finite coefficient algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Depth

open Filter Finset PowerSeries
open scoped Topology

variable {σ : Type*} {l : Filter σ} {m : ℕ} {p : σ → PowerSeries ℝ}

def UnitLimit (l : Filter σ) (m : ℕ) (p : σ → PowerSeries ℝ) : Prop :=
  ∀ k ≤ m, Tendsto (fun s => coeff k (p s)) l (𝓝 (coeff k (1 : PowerSeries ℝ)))

theorem UnitLimit.constant (h : UnitLimit l m p) :
    Tendsto (fun s => coeff 0 (p s)) l (𝓝 1) := by
  simpa only [coeff_one, ite_true] using h 0 (Nat.zero_le _)

theorem UnitLimit.positive (h : UnitLimit l m p) (i : ℕ) (hi : i+1 ≤ m) :
    Tendsto (fun s => coeff (i+1) (p s)) l (𝓝 0) := by
  simpa only [coeff_one, Nat.succ_ne_zero, ite_false] using h _ hi

theorem cancel_limit {a x : σ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (ha : Tendsto a l (𝓝 c)) (hx : Tendsto (fun s => a s * x s) l (𝓝 0)) :
    Tendsto x l (𝓝 0) := by
  have ht := hx.div ha hc
  rw [zero_div] at ht
  exact ht.congr' ((ha.eventually_ne hc).mono fun _ hs => mul_div_cancel_left₀ _ hs)

private theorem square_coefficient (p : PowerSeries ℝ) (n : ℕ) :
    coeff (n+1) (p^2) = 2 * coeff 0 p * coeff (n+1) p +
      ∑ i ∈ range n, coeff (i+1) p * coeff (n-i) p := by
  rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ,
    sum_range_succ', Nat.sub_self, Nat.sub_zero]
  simp only [Nat.succ_sub_succ_eq_sub]
  ring

theorem root (hp : ∀ᶠ s in l, 0 ≤ coeff 0 (p s))
    (hh : UnitLimit l m (fun s => p s ^ 2)) : UnitLimit l m p := by
  have h₀ : Tendsto (fun s => coeff 0 (p s)) l (𝓝 1) := by
    have ht := hh.constant
    simp only [coeff_zero_eq_constantCoeff_apply, map_pow] at ht
    have hu := ht.sqrt
    rw [Real.sqrt_one] at hu
    refine hu.congr' ?_
    filter_upwards [hp] with s hs
    rw [coeff_zero_eq_constantCoeff_apply] at hs ⊢
    exact Real.sqrt_sq hs
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simpa only [coeff_one, ite_true] using h₀
    | succ n =>
      have hs : Tendsto (fun s => ∑ i ∈ range n, coeff (i+1) (p s) * coeff (n-i) (p s))
          l (𝓝 0) := by
        rw [← show (∑ _i ∈ range n, (0:ℝ)) = 0 from sum_const_zero]
        apply tendsto_finsetSum
        intro i hi
        have hi' := mem_range.mp hi
        have ht := (ih (i+1) (by omega) (by omega)).mul (ih (n-i) (by omega) (by omega))
        simpa only [coeff_one, Nat.succ_ne_zero, ite_false, zero_mul] using ht
      rw [coeff_one, ite_eq_right (Nat.succ_ne_zero _)]
      have hu := (hh.positive n hk).sub hs
      simp only [square_coefficient, add_sub_cancel_right, sub_zero] at hu
      exact cancel_limit (by norm_num) (h₀.const_mul 2) hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Depth
end
