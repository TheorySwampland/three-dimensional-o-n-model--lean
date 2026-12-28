module

public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Budget
public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Dilate
public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Convex
import Mathlib.Tactic

/-! Shrinking all amplitudes touched by the new path at once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign

open MeasureTheory PhaseDiagram
open FixedCenter.Large
open scoped Topology InnerProductSpace

variable {I T : Type} {N : ℕ+}

variable [Fintype I] [DecidableEq I] {A : I → I → ℝ} {c : I → ℝ}

structure Data (A : I → I → ℝ) (c : I → ℝ) (B : ℝ) : Prop where
  symm : ∀ i j, A i j = A j i
  edge : ∀ i j, 0 ≤ A i j
  source : ∀ i, 0 ≤ c i
  bound : Budget A c B
  pos : 0 < B

variable {B : ℝ} (d : Data A c B) {x : I → ℝ}

include d

theorem Data.entry_le (hx : ∀ i, |x i| ≤ 3) (i j : I) :
    entry A c i j x ≤ Real.exp 9 * mass A c x := by
  have h (i) : m A c x i ≤ 3 := (le_abs_self _).trans ((abs_m_le d.symm x i).trans (hx i))
  refine (div_le_iff₀ (mass_pos x)).mp ((M_le_product d.symm d.edge d.source x i j).trans ?_)
  have := mul_le_mul (h i) (h j) (m_nonneg d.symm d.edge d.source x j) (by norm_num)
  linarith [Real.add_one_le_exp 9]

theorem Data.expand (hx : 0 ≤ x) (hx' : x ≤ 1) (S : Finset I) (i j : I) :
    entry A c i j (dilate S 1 x) ≤ Real.exp (B * S.card + 9) * mass A c x := by
  have hp := dilate_nonneg S 1 hx
  have hx3 (k) : x k ≤ 3 := (show x k ≤ 1 from hx' k).trans (by norm_num)
  have hu (k) : dilate S 1 x k ≤ 3 := by
    dsimp [dilate]
    split
    · exact (mul_le_of_le_one_right (Real.exp_pos _).le (show x k ≤ 1 from hx' k)).trans
        Real.exp_one_lt_three.le
    exact hx3 k
  have he := d.bound.finite d.symm hp hu hx hx3 S fun k hk => by simp [dilate, hk]
  refine (d.entry_le (fun k => by rw [abs_of_nonneg (hp k)]; exact hu k) i j).trans ?_
  rw [add_comm, Real.exp_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left he (Real.exp_pos _).le

/-- Positive series interpolation replaces a cutoff on the number of copies at the visited sites. -/
theorem Data.shrink (hx : 0 ≤ x) (hx' : x ≤ 1) (S : Finset I) (i j : I)
    {t : ℝ} (ht : Real.exp (-t) ≤ M A c x i j) {n : ℕ} (hn : 0 < n) :
    entry A c i j x ≤ Real.exp ((B * S.card + 9 + t) / n) *
      entry A c i j (dilate S (-(n : ℝ)⁻¹) x) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine (entry_cone d.symm d.edge d.source i j).previous S hx (Real.exp_pos _) hn ?_
  rw [mul_inv_cancel₀ hn'.ne', ← Real.exp_natCast_mul,
    mul_div_cancel₀ _ hn'.ne', Real.exp_add, mul_assoc]
  refine (d.expand hx hx' S i j).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  have h := (le_div_iff₀ (mass_pos x)).mp ht
  rwa [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign
end
