module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal.Cone
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal.System
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The Fourier integrals are nonnegative and monotone in all radii,
uniform-phase-diagram/arm/lift.md, lines 78–83. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal

open Function

variable {V : Type} [Fintype V] [DecidableEq V] {B : V → V → ℝ} {g : V}

theorem value_le_update (hB : Coupling B) (r : V → ℤ) {R : V → ℝ} (hR : ∀ y, 0 ≤ R y) (x : V)
    {t : ℝ} (ht : R x ≤ t) : value B r R ≤ value B r (update R x t) := by
  have hm : MonotoneOn (fun s => value B r (update R x s)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ => (hasDerivAt_value hB r R x s).continuousAt.continuousWithinAt)
      (fun s _ => (hasDerivAt_value hB r R x s).differentiableAt.differentiableWithinAt)
      fun s hs => ?_
    rw [interior_Ici, Set.mem_Ioi] at hs
    rw [(hasDerivAt_value hB r R x s).deriv]
    have hu (y : V) : 0 ≤ update R x s y := by
      by_cases h : y = x
      · subst h
        rw [update_self]
        exact hs.le
      · rw [update_of_ne h]
        exact hR y
    exact Finset.sum_nonneg fun y _ => mul_nonneg (mul_nonneg (hB.nonneg x y) (hR y))
      (mul_nonneg (by norm_num) (add_nonneg (value_nonneg hB _ hu) (value_nonneg hB _ hu)))
  have h := hm (Set.mem_Ici.mpr (hR x)) (Set.mem_Ici.mpr ((hR x).trans ht)) ht
  simpa only [update_eq_self] using h

/-- Monotonicity in all radii. -/
theorem value_mono (hB : Coupling B) (r : V → ℤ) {R Q : V → ℝ} (hR : ∀ y, 0 ≤ R y) (h : R ≤ Q) :
    value B r R ≤ value B r Q := by
  have h1 (S : Finset V) : value B r R ≤ value B r (S.piecewise Q R) := by
    induction S using Finset.induction_on with
    | empty => rw [Finset.piecewise_empty]
    | insert x S hx ih =>
      rw [Finset.piecewise_insert]
      refine ih.trans (value_le_update hB r (fun y => ?_) x ?_)
      · by_cases hy : y ∈ S
        · rw [Finset.piecewise_eq_of_mem _ _ _ hy]
          exact (hR y).trans (h y)
        · rw [Finset.piecewise_eq_of_notMem _ _ _ hy]
          exact hR y
      · rw [Finset.piecewise_eq_of_notMem _ _ _ hx]
        exact h x
  simpa using h1 Finset.univ

/-- The integrals without field. -/
def vacant (B : V → V → ℝ) (g : V) : Field V := fun r =>
  ⟨fun R => value B r (update R g 0),
    (continuous_value B r).comp (continuous_id.update g continuous_const)⟩

theorem vacant_apply (r : V → ℤ) (R : V → ℝ) : vacant B g r R = value B r (update R g 0) := rfl

theorem isPos_vacant (hB : Coupling B) : IsPos (vacant B g) := fun r _ hR =>
  value_nonneg hB r fun x => (update_box hR g ⟨le_rfl, zero_le_one⟩ x).1

theorem isMono_vacant (hB : Coupling B) : IsMono (vacant B g) := fun r _ hR _ _ h =>
  value_mono hB r (fun x => (update_box hR g ⟨le_rfl, zero_le_one⟩ x).1)
    (update_le_update_iff.mpr ⟨le_rfl, fun y _ => h y⟩)

/-- The sum of single charges as an operator argument. -/
def charges (B : V → V → ℝ) (g : V) (w : V → ℝ) : Field V := fun r =>
  ⟨single B g w r, continuous_finsetSum _ fun k _ => continuous_const.mul
    ((continuous_apply k).mul (vacant B g (r + hop k g)).continuous)⟩

theorem charges_apply (w : V → ℝ) (r : V → ℤ) (R : V → ℝ) :
    charges B g w r R = ∑ k ∈ Finset.univ.erase g, w k * (R k * vacant B g (r + hop k g) R) := rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal
end
