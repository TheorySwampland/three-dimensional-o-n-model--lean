module

public import Mathlib.Basic.Real.Basic
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Sample

/-! Independent insertion parameters, their finite sums, and the operation of fixing one coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Insert

open Finset

open Function

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Zero α] {s t : Finset ι} {i j : ι}
  {U : ι → Finset α} {q : ι → α → ℝ} {z : ι → α} {F G : (ι → α) → ℝ}

def integral (U : ι → Finset α) (q : ι → α → ℝ) (s : Finset ι) (z : ι → α)
    (F : (ι → α) → ℝ) :=
  ∑ y ∈ sample U s, (∏ i ∈ s, q i (y i)) * F (paste s y z)

def set (i : ι) (x : α) (F : (ι → α) → ℝ) (z : ι → α) := F (update z i x)

def contract (U : ι → Finset α) (i : ι) (a : α → ℝ) (F : (ι → α) → ℝ)
    (z : ι → α) := ∑ x ∈ U i, a x * set i x F z

theorem integral_empty (U : ι → Finset α) (q : ι → α → ℝ) (z : ι → α) (F : (ι → α) → ℝ) :
    integral U q ∅ z F = F z := by
  simp [integral, sample_empty]
  exact congrArg F (funext fun i => by simp [paste])

theorem integral_congr (h : ∀ z, F z = G z) :
    integral U q s z F = integral U q s z G := by rw [funext h]

theorem integral_weight {q' : ι → α → ℝ} (h : ∀ i ∈ s, q i = q' i) :
    integral U q s z F = integral U q' s z F := by
  refine sum_congr rfl fun y _ => congrArg (· * F (paste s y z)) ?_
  exact prod_congr rfl fun i hi => congrFun (h i hi) _

theorem integral_sum {J : Type} (D : Finset J) (f : J → (ι → α) → ℝ) :
    integral U q s z (fun y => ∑ a ∈ D, f a y) =
      ∑ a ∈ D, integral U q s z (f a) := by
  simp only [integral, mul_sum]
  rw [sum_comm]

theorem integral_mul (a : ℝ) (F : (ι → α) → ℝ) :
    integral U q s z (fun y => a * F y) = a * integral U q s z F := by
  rw [integral, integral, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem integral_sub (F G : (ι → α) → ℝ) :
    integral U q s z (fun y => F y - G y) = integral U q s z F - integral U q s z G := by
  simp only [integral, mul_sub, sum_sub_distrib]

theorem sum_one (U : ι → Finset α) (i : ι) (F : (ι → α) → ℝ) :
    ∑ y ∈ sample U {i}, F y = ∑ x ∈ U i, F (update (0 : ι → α) i x) := by
  have he (y) (hy : y ∈ sample U {i}) : update (0 : ι → α) i (y i) = y := by
    funext j
    by_cases hj : j = i
    · subst j
      exact update_self ..
    · rw [update_of_ne hj, (mem_sample.1 hy).2 j (by simpa using hj)]
      rfl
  refine sum_nbij' (fun y => y i) (fun x => update (0 : ι → α) i x)
    (fun y hy => (mem_sample.1 hy).1 _ (mem_singleton_self _)) ?_ he
    (fun _ _ => update_self ..) (fun y hy => congrArg F (he y hy).symm)
  intro x hx
  simp [mem_sample, hx]
  exact fun _ h => update_of_ne h ..

omit [Fintype ι] [Zero α] in
theorem paste_set (hi : i ∉ s) (z y : ι → α) (x : α) :
    paste s y (update z i x) = update (paste s y z) i x := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [paste, hi]
  · simp [paste, hj]

theorem integral_set (hi : i ∉ s) (x : α) :
    integral U q s z (set i x F) = integral U q s (update z i x) F := by
  simp only [integral, set, paste_set hi]

theorem integral_insert (hi : i ∉ s) :
    integral U q (insert i s) z F = ∑ x ∈ U i, q i x * integral U q s z (set i x F) := by
  rw [integral, ← singleton_union, sum_paste (disjoint_singleton_left.2 hi), sum_one]
  refine sum_congr rfl fun x _ => ?_
  rw [integral, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have h : paste ({i} ∪ s) (paste {i} (update (0 : ι → α) i x) y) z = update (paste s y z) i x := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [paste]
    · simp [paste, hj]
  rw [h, singleton_union, prod_insert hi, set, ← mul_assoc, paste, ite_eq_left (mem_singleton_self _),
    update_self]
  refine congrArg (· * _) (congrArg (q i x * ·) (prod_congr rfl fun j hj => ?_))
  rw [paste, ite_eq_right (show j ∉ ({i} : Finset ι) by
    exact fun he => hi (mem_singleton.1 he ▸ hj))]

theorem integrate (hi : i ∉ s) (a : α → ℝ) :
    integral U q s z (contract U i a F) = integral U (update q i a) (insert i s) z F := by
  rw [integral_insert hi, update_self]
  unfold contract
  rw [integral_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_mul]
  exact congrArg _ (integral_weight fun j hj =>
    (update_of_ne (ne_of_mem_of_not_mem hj hi) _ _).symm)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Insert
end
