module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Induction.Diameter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant.Branch

/-! Connect all roots to a single distinguished root. Each new edge
is at most the diameter. Its weight pays for one of the old root marks,
leaving a single diameter factor at the new root. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Induction

open Cumulant Forest Finset
open StatisticalMechanics.PhaseDiagram (LatticeBond)

variable {I : Type} [Fintype I] [DecidableEq I] {R : ℕ} {a D : ℝ}
  {x : I → LatticeBond} {π : Partition I} {t : Finset I → Cumulant.Tree I}
  {s : Finset I} {p : ↥(sᶜ) → I}

private theorem connect (hR : 0 < R) (ha : 0 ≤ a) (hd : Diameter x D)
    (hs : s.Nonempty) (ho : Ordered s p) :
    ∃ u : Cumulant.Tree I, u.Fits univ ∧
      Forest.weight R a s p x (fun _ => D) ≤ u.product R a x univ * mark R a D := by
  obtain ⟨w,hw⟩ := hs
  obtain ⟨rank,_,hp⟩ := ho
  let u : Cumulant.Tree I := {
    root := w
    parent := fun i => if h : i ∈ sᶜ then p ⟨i,h⟩ else w
    rank := fun i => if i = w then 0 else rank i + 1 }
  have hu : u.Fits univ := by
    refine ⟨mem_univ _,fun i _ hi => ⟨mem_univ _,?_⟩⟩
    change i ≠ w at hi
    dsimp only [u]
    rw [ite_eq_right hi]
    by_cases h : i ∈ sᶜ
    · rw [dite_eq_left h]
      split_ifs
      · exact Nat.succ_pos _
      · exact Nat.succ_lt_succ (hp ⟨i,h⟩)
    · rw [dite_eq_right h,ite_eq_left rfl]
      exact Nat.succ_pos _
  refine ⟨u,hu,?_⟩
  have hlink (i : I) :
      Forest.edge R s p x i + (if i ∈ s then height R D else 0) ≤
        u.link R x i + (if i = w then height R D else 0) := by
    unfold Forest.edge Tree.link
    dsimp only [u]
    by_cases hi : i ∈ s
    · rw [dite_eq_right (notMem_compl.mpr hi),ite_eq_left hi,
        dite_eq_right (notMem_compl.mpr hi),zero_add]
      by_cases he : i = w
      · rw [ite_eq_left he,ite_eq_left he,zero_add]
      rw [ite_eq_right he,ite_eq_right he,add_zero]
      exact max_le_max le_rfl (Real.log_le_log (div_pos (Nat.cast_pos.mpr hR) hd.pos)
        (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (gap_pos ..) (hd.1 i w)))
    · have he : i ≠ w := fun h => hi (h.symm ▸ hw)
      simp only [dite_eq_left (mem_compl.mpr hi),ite_eq_right hi,ite_eq_right he,le_refl]
  have hsum := sum_le_sum (s := univ) fun i _ => hlink i
  simp only [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,
    filter_eq',mem_univ,↓reduceIte,sum_singleton] at hsum
  rw [Tree.product,mark,← Real.exp_add,← mul_add]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum ha)

theorem join [Nonempty I] (hR : 0 < R) (ha : 0 ≤ a) (hd : Diameter x D)
    (ht : Covers π t) :
    ∃ u : Cumulant.Tree I, u.Fits univ ∧
      (∏ A ∈ π.parts, branch R a x (fun _ => D) (t A) A) ≤
        u.product R a x univ * mark R a D := by
  have hn : (seed π t).Nonempty :=
    (π.parts_nonempty univ_nonempty.ne_empty).image _
  rw [ht.branch]
  exact connect hR ha hd hn ht.ordered

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Induction
end
