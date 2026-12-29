module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bit.Pair
import Mathlib.Tactic.Ring

/-! Changing finitely many digits accumulates their one-digit ratio bounds. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel.Tail

open MeasureTheory Set UniqueCFT.Entropy
open Plane

private theorem read_erase {F : Finset Bit} {i : Bit} (hi : i ∈ F) (x : Bit → Bool) :
    cylinder (readPattern F x) =
      cylinder (Bit.value i (x i)) ∩ cylinder (readPattern (F.erase i) x) := by
  have hd : Disjoint ({i} : Finset Bit) (F.erase i) :=
    Finset.disjoint_singleton_left.mpr (Finset.notMem_erase _ _)
  have he : {i} ∪ F.erase i = F := by
    rw [Finset.singleton_union, Finset.insert_erase hi]
  let e := split hd he
  have hz : e (readPattern F x) = (Bit.value i (x i),readPattern (F.erase i) x) := by
    rw [show e = split hd he from rfl, split_readPattern]
    congr 1
    funext j
    change x j = x i
    congr 1
    exact Finset.mem_singleton.mp j.2
  rw [← cylinder_split_symm hd he, ← hz, e.symm_apply_apply]

private theorem one_digit {μ : ProbabilityMeasure (Bit → Bool)} {F : Finset Bit}
    {i : Bit} {d : ℝ} (hd : 0 ≤ d) (hi : i ∈ F) (hp : Bit.Pair μ i d)
    {x y : Bit → Bool} (he : ∀ j ∈ F, j ≠ i → x j = y j) :
    μ.toMeasure.real (cylinder (readPattern F x)) ≤
      Real.exp (2*d) * μ.toMeasure.real (cylinder (readPattern F y)) := by
  have hz : readPattern (F.erase i) x = readPattern (F.erase i) y := by
    funext j
    exact he j (Finset.mem_of_mem_erase j.2) (Finset.ne_of_mem_erase j.2)
  rw [read_erase hi x, read_erase hi y]
  change Bit.mass μ i (x i) (readPattern (F.erase i) x) ≤
    Real.exp (2*d) * Bit.mass μ i (y i) (readPattern (F.erase i) y)
  rw [hz]
  have h := hp (F.erase i) (Finset.notMem_erase _ _) (readPattern (F.erase i) y)
  have h₀ : 1 ≤ Real.exp (2*d) := Real.one_le_exp (mul_nonneg zero_le_two hd)
  cases hx : x i <;> cases hy : y i
  · exact le_mul_of_one_le_left measureReal_nonneg h₀
  · exact h.1
  · exact h.2
  · exact le_mul_of_one_le_left measureReal_nonneg h₀

private theorem word_ratio {μ : ProbabilityMeasure (Bit → Bool)} (F T : Finset Bit)
    (hT : T ⊆ F) (d : Bit → ℝ) (hd : ∀ i ∈ T, 0 ≤ d i)
    (hp : ∀ i ∈ T, Bit.Pair μ i (d i))
    (x y : Bit → Bool) (he : ∀ i ∈ F, i ∉ T → x i = y i) :
    μ.toMeasure.real (cylinder (readPattern F x)) ≤
      Real.exp (2 * ∑ i ∈ T, d i) * μ.toMeasure.real (cylinder (readPattern F y)) := by
  induction T using Finset.induction_on generalizing x with
  | empty =>
    have hxy : readPattern F x = readPattern F y := by
      funext j
      exact he j j.2 (Finset.notMem_empty _)
    simp [hxy]
  | @insert i T hi ih =>
    let z := Function.update x i (y i)
    have hiF : i ∈ F := hT (Finset.mem_insert_self ..)
    have hxz : ∀ j ∈ F, j ≠ i → x j = z j := by
      intro j _ hj
      simp [z, Function.update_of_ne hj]
    have hzy : ∀ j ∈ F, j ∉ T → z j = y j := by
      intro j hj hjT
      by_cases hj' : j = i
      · subst j
        simp [z]
      · rw [show z j = x j from Function.update_of_ne hj' _ _]
        exact he j hj (fun h => (Finset.mem_insert.mp h).elim hj' hjT)
    have hsub : T ⊆ insert i T := Finset.subset_insert ..
    have h₁ := one_digit (hd _ (Finset.mem_insert_self ..)) hiF (hp _ (Finset.mem_insert_self ..)) hxz
    have h₂ := ih (hsub.trans hT) (fun j hj => hd j (hsub hj)) (fun j hj => hp j (hsub hj)) z hzy
    refine h₁.trans ((mul_le_mul_of_nonneg_left h₂ (Real.exp_pos _).le).trans_eq ?_)
    rw [← mul_assoc, ← Real.exp_add, Finset.sum_insert hi]
    congr 2
    ring

theorem pattern_ratio {μ : ProbabilityMeasure (Bit → Bool)} {F T : Finset Bit}
    (hT : T ⊆ F) (d : Bit → ℝ) (hd : ∀ i ∈ T, 0 ≤ d i)
    (hp : ∀ i ∈ T, Bit.Pair μ i (d i))
    (x y : UniqueCFT.Entropy.Pattern F) (he : ∀ i : F, i.1 ∉ T → x i = y i) :
    μ.toMeasure.real (cylinder x) ≤
      Real.exp (2 * ∑ i ∈ T, d i) * μ.toMeasure.real (cylinder y) := by
  let extend (p : UniqueCFT.Entropy.Pattern F) (i : Bit) : Bool :=
    if hi : i ∈ F then p ⟨i,hi⟩ else false
  have hr (p : UniqueCFT.Entropy.Pattern F) : readPattern F (extend p) = p := by
    funext i
    exact dite_eq_left i.2
  have he' : ∀ i ∈ F, i ∉ T → extend x i = extend y i := by
    intro i hi hj
    simpa only [extend, hi, dite_true] using he ⟨i,hi⟩ hj
  simpa only [hr] using word_ratio F T hT d hd hp (extend x) (extend y) he'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel.Tail
end
