module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Chance.Definition

/-! Exchange a selected endpoint with an unselected one. The
Bernoulli weights of the two configurations have a fixed ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Chance

open Finset Moderate
variable {T : Type} [Fintype T] [DecidableEq T] {p h t D L : ℝ}

open Function

omit [DecidableEq T] in
@[simp] theorem mem_selected (ω : T → Bool) (i : T) : i ∈ selected ω ↔ ω i = true :=
  mem_filter.trans (and_iff_right (mem_univ i))

omit [DecidableEq T] in
@[simp] theorem mem_vacant (ω : T → Bool) (i : T) : i ∈ vacant ω ↔ ω i = false :=
  mem_filter.trans (and_iff_right (mem_univ i))

omit [Fintype T] in
@[simp] theorem force_self (ω : T → Bool) (i : T) : force ω i i = true := update_self _ _ _

omit [Fintype T] in
theorem force_other (ω : T → Bool) {i j : T} (h : j ≠ i) : force ω i j = ω j :=
  update_of_ne h _ _

omit [Fintype T] in
theorem both_self (ω : T → Bool) (i : T) : both ω i i = force ω i := by
  simp [both, force]

theorem selected_force (ω : T → Bool) (i : T) :
    selected (force ω i) = insert i (selected ω) := by
  ext j
  by_cases h : j = i
  · simp [h]
  · simp [h, force_other ω h]

theorem selected_both (ω : T → Bool) (i j : T) :
    selected (both ω i j) = insert j (insert i (selected ω)) := by
  rw [both, selected_force, selected_force]

/-- Change the distinguished bit from false to true and keep the exact
probability ratio before any estimate of the denominator. -/
theorem force_eq (p : ℝ) (i : T) (F : (T → Bool) → ℝ) :
    (1-p) * (∑ ω, coin p ω * (if ω i = true then F ω else 0)) =
      p * (∑ ω, coin p ω * (if ω i = false then F (force ω i) else 0)) := by
  let r (ω : T → Bool) := ∏ k ∈ univ.erase i, if ω k then p else 1-p
  have hc (ω) : coin p ω = (if ω i then p else 1-p) * r ω :=
    (mul_prod_erase univ (fun k => if ω k then p else 1-p) (mem_univ i)).symm
  have hr (ω b) : r (update ω i b) = r ω :=
    prod_congr rfl fun k hk => by rw [update_of_ne (ne_of_mem_erase hk)]
  have hf : Involutive (fun ω : T → Bool => update ω i (!ω i)) := fun ω => by simp
  rw [← Equiv.sum_comp hf.toPerm (fun ω => coin p ω * (if ω i = true then F ω else 0)),
    mul_sum, mul_sum]
  refine sum_congr rfl fun ω _ => ?_
  change (1-p) * (coin p (update ω i (!ω i)) *
    (if update ω i (!ω i) i = true then F (update ω i (!ω i)) else 0)) = _
  rw [hc, hc, hr, update_self]
  cases h : ω i <;> simp [force]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Chance
end
