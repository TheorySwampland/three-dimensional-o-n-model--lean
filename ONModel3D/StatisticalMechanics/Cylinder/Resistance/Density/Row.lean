module

public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Range
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Site.Heap
import Mathlib.Tactic

/-! A row with a small total truncated log difference has a large
two-leg weight relative to the drawn leg. The diagonal anchor and
the row use the same cube, including all its translated points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance

open Finset Typical
open Cylinder.Sign (axis interaction conduct trial level)

variable {T : Type} {N : ℕ+}

theorem axis_bound (σ : T → Spin N) : |axis σ| ≤ 1 :=
  fun i => FixedCenter.Moderate.Site.abs_spin_le (σ i) 0

namespace Density

variable [AddCommGroup T] [Fintype T] [DecidableEq T] {β h τ a : ℝ} {n : ℕ}
    {p : Site →+ T} {σ : T → Spin N}

def row (β : ℝ) (p : Site →+ T) (h τ : ℝ) (n : ℕ) (j : T) (σ : T → Spin N) (u : Site) :=
  ∑ v ∈ cube n, trial (interaction β p) (fun _ => h) |axis σ| j (fun y =>
    |level (interaction β p) (fun _ => h) (2 * (τ * n)) (j + p u) y -
      level (interaction β p) (fun _ => h) (2 * (τ * n)) (j + p v) y|)

theorem nonneg (hβ : 0 < β) (hh : 0 < h) (j : T) (u : Site) :
    0 ≤ row β p h τ n j σ u := by
  have he := Sign.interaction_nonneg hβ.le p
  have hf := Sign.first_nonneg (Sign.interaction_symm β p) he (fun _ => hh.le) j |axis σ|
  exact sum_nonneg fun _ _ => Sign.trial_nonneg he (fun _ => hh.le) hf (fun _ => abs_nonneg _)

private theorem scalar {t r z V : ℝ} (ha : 0 < a) (ht : 0 < t) (hv : 0 < V)
    (he : Real.exp (-t) ≤ a/8) (hz : z ≤ (a/8)*t*V)
    (h : a*V/2 ≤ V * (Real.exp t * r + Real.exp (-t)) + t⁻¹*z) :
    Real.exp (-(2*t)) ≤ r := by
  by_contra! hr
  have hm : Real.exp t * r < Real.exp (-t) := by
    refine (mul_lt_mul_of_pos_left hr (Real.exp_pos _)).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring
  have hh : t⁻¹ * z ≤ a/8 * V := by
    rw [inv_mul_le_iff₀ ht]
    exact hz.trans_eq (by ring)
  linarith only [h,hh,mul_lt_mul_of_pos_left (hm.trans_le he) hv,
    mul_le_mul_of_nonneg_left he hv.le,mul_pos ha hv]

theorem ratio (hβ : 0 < β) (hh : 0 < h) (ha : 0 < a) (hτ : 0 < τ) (hn : 0 < n)
    (j : T) (hj : 0 < Sign.field β p h σ j)
    (hA : a * (n:ℝ)^3 ≤ Sign.diagonal β p h n j σ)
    (he : Real.exp (-(τ*n)) ≤ a/8) {u : Site}
    (hz : row β p h τ n j σ u ≤ (a/8) * (τ*n) * (n:ℝ)^3) :
    Real.exp (-(2*(τ*n))) ≤ conduct β p h σ (j + p u) j / Sign.field β p h σ j := by
  let A := interaction β p
  let c := fun _ : T => h
  let x := |axis σ|
  let y (v : Site) := j + p v
  have ht : 0 < τ*n := by positivity
  have hs := Sign.interaction_symm β p
  have hE := Sign.interaction_nonneg hβ.le p
  have hX : ∀ i, |x i| ≤ 1 := fun i => by
    rw [abs_of_nonneg (show 0 ≤ x i from abs_nonneg _)]
    exact axis_bound σ i
  have hm : 0 < Sign.m A c x j := by
    rw [show x = |axis σ| from rfl,Sign.m_abs]
    exact hj
  have hf : 0 < Sign.first A c j x := by
    rw [Sign.m,div_pos_iff_of_pos_right (Sign.mass_pos _)] at hm
    exact hm
  have h₁ : a * (n:ℝ)^3 ≤ ∑ v ∈ cube n, Sign.M A c x (y v) (y v) := by
    rw [show x = |axis σ| from rfl,Sign.M_abs]
    exact hA
  unfold conduct Sign.field
  rw [← Sign.M_abs,← Sign.m_abs]
  apply scalar ha ht (by positivity : 0 < (n:ℝ)^3) he hz
  have hp (v : Site) : Sign.M A c x (y v) (y v) / 2 ≤
      Sign.M A c x (y v) j / Sign.m A c x j := by
    rw [le_div_iff₀ hm,div_mul_eq_mul_div]
    exact Sign.M_anchor hs hE (fun _ => hh.le) _ _ (hX _)
  have hu := sum_le_sum (s := cube n) fun v _ =>
    (hp v).trans (Sign.M_le_level hs hE (fun _ => hh.le) (abs_nonneg _) (axis_bound σ)
      ht (y u) (y v) hf)
  rw [← sum_div,sum_add_distrib,sum_const,cube_card,nsmul_eq_mul,Nat.cast_pow,
    ← mul_sum] at hu
  exact (div_le_div_of_nonneg_right h₁ zero_le_two).trans hu

end Density
end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance
end
