module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Chance.Average

/-! Forcing one or two endpoints on an arbitrary nonnegative test.
The off-diagonal test uses the other coin only while it is fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Chance

open Finset Moderate
variable {T : Type} [Fintype T] [DecidableEq T] {p h t D L : ℝ}

theorem single_le (hp : 0 < p) (hp₁ : p ≤ 1/2) (i : T) (F : (T → Bool) → ℝ)
    (hF : ∀ ω, 0 ≤ F ω) :
    (∑ ω, coin p ω * (if ω i = true then F ω else 0)) ≤
      2*p * (∑ ω, coin p ω * (if ω i = false then F (force ω i) else 0)) := by
  have hn : 0 ≤ ∑ ω, coin p ω * (if ω i = true then F ω else 0) :=
    sum_nonneg fun ω _ => mul_nonneg (Variance.coin_nonneg hp.le (by linarith) ω)
      (ite_nonneg (hF ω) le_rfl)
  linarith only [force_eq p i F, mul_nonneg (sub_nonneg.mpr hp₁) hn]

theorem double_le (hp : 0 < p) (hp₁ : p ≤ 1/2) (i j : T) (hj : j ≠ i)
    (F : (T → Bool) → ℝ) (hF : ∀ ω, 0 ≤ F ω) :
    (∑ ω, coin p ω * (if ω i = true ∧ ω j = true then F ω else 0)) ≤
      4*p^2 * (∑ ω, coin p ω * (if ω i = false ∧ ω j = false then F (both ω i j) else 0)) := by
  have h₁ := single_le hp hp₁ j (fun ω => if ω i = true then F ω else 0)
    (fun ω => ite_nonneg (hF ω) le_rfl)
  have h₂ := single_le hp hp₁ i (fun ω => if ω j = false then F (force ω j) else 0)
    (fun ω => ite_nonneg (hF _) le_rfl)
  have swap (ω : T → Bool) (b : Bool) : (ω j = b ∧ ω i = true) ↔ (ω i = true ∧ ω j = b) := and_comm
  simp only [force_other _ hj.symm, ← ite_and, swap] at h₁
  simp only [force_other _ hj, ← ite_and] at h₂
  refine h₁.trans ?_
  rw [show 4*p^2 = 2*p*(2*p) by ring, mul_assoc (2*p) (2*p)]
  exact mul_le_mul_of_nonneg_left h₂ (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Chance
end
