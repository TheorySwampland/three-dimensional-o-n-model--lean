module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.Input
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Averages over one coin of the visits, moderate.md, section 四, paragraph 揭示次序. A coin
which is not used by a factor can be averaged in the other one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep

open MeasureTheory

namespace Visit

variable {I C : Type} {n m : ℕ} (V : Visit I C n m)

theorem chance_nonneg (hp : 0 ≤ V.p) (hp' : V.p ≤ 1) (ω : Fin n → Bool) : 0 ≤ V.chance ω := by
  refine Finset.prod_nonneg fun i _ => ?_
  split_ifs <;> linarith

/-- The average over the coin `i` can be taken first. -/
theorem sum_chance (i : Fin n) (F : (Fin n → Bool) → ℝ) :
    ∑ ω, V.chance ω * F ω = ∑ ω, V.chance ω *
      (V.p * F (Function.update ω i true) + (1 - V.p) * F (Function.update ω i false)) := by
  let r (ω : Fin n → Bool) : ℝ := ∏ k ∈ Finset.univ.erase i, if ω k then V.p else 1 - V.p
  have hr (ω) : V.chance ω = (if ω i then V.p else 1 - V.p) * r ω :=
    (Finset.mul_prod_erase Finset.univ (fun k => if ω k then V.p else 1 - V.p)
      (Finset.mem_univ i)).symm
  have hu (ω b) : r (Function.update ω i b) = r ω :=
    Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have hf : Function.Involutive fun ω : Fin n → Bool => Function.update ω i (!ω i) := fun ω => by
    simp
  have hs (G : (Fin n → Bool) → ℝ) :
      ∑ ω : Fin n → Bool, G (Function.update ω i (!ω i)) = ∑ ω, G ω :=
    Equiv.sum_comp hf.toPerm G
  let L (ω : Fin n → Bool) : ℝ :=
    V.p * F (Function.update ω i true) + (1 - V.p) * F (Function.update ω i false)
  change ∑ ω, V.chance ω * F ω = ∑ ω, V.chance ω * L ω
  have key : ∑ ω : Fin n → Bool, (V.chance ω * F ω +
      V.chance (Function.update ω i (!ω i)) * F (Function.update ω i (!ω i))) =
      ∑ ω : Fin n → Bool, (V.chance ω * L ω +
        V.chance (Function.update ω i (!ω i)) * L (Function.update ω i (!ω i))) := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    have e : Function.update ω i (ω i) = ω := Function.update_eq_self i ω
    rw [hr ω, hr (Function.update ω i (!ω i)), hu]
    cases h : ω i <;> rw [h] at e <;> simp only [L, Function.update_idem, Function.update_self,
      Bool.not_false, Bool.not_true, ite_true, Bool.false_eq_true, ite_false, e] <;> ring
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hs fun ω => V.chance ω * F ω,
    hs fun ω => V.chance ω * L ω] at key
  linarith

/-- A quantity which does not use the coin `i` is independent of it. -/
theorem sum_chance_coin (i : Fin n) (F : (Fin n → Bool) → ℝ)
    (hF : ∀ ω b, F (Function.update ω i b) = F ω) :
    ∑ ω, V.chance ω * (if ω i then F ω else 0) = V.p * ∑ ω, V.chance ω * F ω := by
  rw [V.sum_chance i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [Function.update_self, hF, ite_true, Bool.false_eq_true, ite_false]
  ring

end Visit

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep
end
