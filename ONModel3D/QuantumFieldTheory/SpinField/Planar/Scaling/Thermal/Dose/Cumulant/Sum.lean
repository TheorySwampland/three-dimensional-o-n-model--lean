module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant.Part

/-! Summation over crossing families. The positions and grouping are
fixed. The trees may depend on the crossing family, and the proof of
injectivity uses only their connected components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant

open Finset Forest
open StatisticalMechanics.PhaseDiagram (LatticeBond)

variable {I L : Type} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {g : I → L} {q : Choice I} {K R : ℕ} {Q : I → Prop} {D a : ℝ}
  {x : I → LatticeBond} {r : I → ℝ}

theorem complete_small (h : Valid g Q K q)
    (hc : ∀ l, (univ.filter fun i => g i = l).card ≤ K) :
    ∀ A ∈ (complete g q).parts, A.card ≤ K := by
  intro A hA
  rw [complete_parts] at hA
  rcases mem_union.mp hA with ha | ha
  · exact (h A ha).2.1
  obtain ⟨_,l,rfl⟩ := mem_leftover.mp ha
  exact (card_le_card fun i hi => mem_filter.mpr ⟨mem_univ i,(mem_residual.mp hi).2⟩).trans
    (hc l)

theorem sum_complete [Nonempty I] (hD : 0 ≤ D)
    (hc : ∀ l, (univ.filter fun i => g i = l).card ≤ K)
    (F : Choice I → ℝ)
    (h : ∀ q ∈ choices g Q K, ∃ t : Finset I → Tree I, Covers (complete g q) t ∧
      |F q| ≤ D * ∏ A ∈ (complete g q).parts, branch R a x r (t A) A) :
    |∑ q ∈ choices g Q K, F q| ≤
      D * ∑ s ∈ roots I K, ∑ p ∈ parents s, Forest.weight R a s p x r := by
  classical
  choose! t ht hb using h
  let w := fun q => glue (complete g q) (t q)
  let W := fun u : Shape I => Forest.weight R a u.1 u.2 x r
  have hin : ∀ q ∈ choices g Q K, w q ∈ (roots I K).sigma parents := by
    intro q hq
    exact mem_sigma.mpr ⟨(ht _ hq).roots (complete_small (mem_choices.mp hq) hc),
      mem_filter.mpr ⟨mem_univ _,(ht _ hq).ordered⟩⟩
  have hi : Set.InjOn w (choices g Q K : Set (Choice I)) := by
    intro q hq q' hq' he
    have h' : Realizes (w q) (complete g q') := he.symm ▸ (ht _ hq').realizes
    exact complete_inj (mem_choices.mp hq) (mem_choices.mp hq')
      ((ht _ hq).realizes.unique h' (ht _ hq).ordered)
  calc
    _ ≤ ∑ q ∈ choices g Q K, |F q| := abs_sum_le_sum_abs ..
    _ ≤ ∑ q ∈ choices g Q K, D * W (w q) := by
      refine sum_le_sum fun q hq => (hb _ hq).trans_eq ?_
      rw [(ht _ hq).branch]
      rfl
    _ = D * ∑ u ∈ (choices g Q K).image w, W u := by rw [sum_image hi,mul_sum]
    _ ≤ D * ∑ u ∈ (roots I K).sigma parents, W u := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_ ?_) hD
      · exact image_subset_iff.mpr hin
      · exact fun _ _ _ => (Real.exp_pos _).le
    _ = _ := by rw [sum_sigma]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant
end
