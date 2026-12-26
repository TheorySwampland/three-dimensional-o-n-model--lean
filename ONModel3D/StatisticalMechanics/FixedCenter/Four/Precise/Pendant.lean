module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise.Refresh
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise.Cost

/-! Replacing one pendant changes the Gibbs density by a uniformly bounded factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise

open MeasureTheory LeeYang Moderate Moderate.Record PhaseDiagram Function
open Moderate.Domination (pendantFactor exp_pendantAction)
open scoped InnerProductSpace

variable {N : ℕ+} {a b : Fin N} (hab : a ≠ b) {s h β : ℝ} {k : ℕ}

include hab in
theorem factor_refresh_le (hs : 0 ≤ s) (hs1 : s ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (u t t' : Spin N) :
    pendantFactor a b s h u t' ≤ Real.exp 6 * pendantFactor a b s h u t := by
  refine (factor_mem hab hs hh u t').2.trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (factor_mem hab hs hh u t).1 (Real.exp_pos 6).le))
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linarith [(abs_le.mp (Compare.abs_inner_le_one u t')).2,
    (abs_le.mp (Compare.abs_inner_le_one u t)).1]

theorem exp_pendant (σ : Config (DyadicTorus k) N) :
    Real.exp (dyadicAction β a b k s h σ) =
      Real.exp (Large.action β (dyadicProjection k) (lower σ)) *
        ∏ y, pendantFactor a b s h (lower σ y) (σ (.inr y)) := by
  have he : Sum.elim (lower σ) (fun y => σ (.inr y)) = σ := by
    funext i
    cases i <;> rfl
  exact (congrArg (fun τ => Real.exp (dyadicAction β a b k s h τ)) he.symm).trans
    (exp_pendantAction β a b k s h _ _)

include hab in
theorem exp_refresh_le (hs : 0 ≤ s) (hs1 : s ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (x : DyadicTorus k) (σ : Config (DyadicTorus k) N) (u : Spin N) :
    Real.exp (dyadicAction β a b k s h (update σ (.inr x) u)) ≤
      Real.exp 6 * Real.exp (dyadicAction β a b k s h σ) := by
  have he : lower (update σ (.inr x) u) = lower σ := by funext y; simp [lower]
  rw [exp_pendant, exp_pendant, he, mul_left_comm (Real.exp 6)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  let f (y : DyadicTorus k) := pendantFactor a b s h (lower σ y) (σ (.inr y))
  let g (y : DyadicTorus k) := pendantFactor a b s h (lower σ y) (update σ (.inr x) u (.inr y))
  have hg : ∏ y ∈ Finset.univ.erase x, g y = ∏ y ∈ Finset.univ.erase x, f y :=
    Finset.prod_congr rfl fun y hy => by simp [g, f, Finset.ne_of_mem_erase hy]
  change ∏ y, g y ≤ Real.exp 6 * ∏ y, f y
  rw [← Finset.mul_prod_erase _ g (Finset.mem_univ x),
    ← Finset.mul_prod_erase _ f (Finset.mem_univ x), hg, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (factor_refresh_le hab hs hs1 hh hh1 _ _ _)
    (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise
end
