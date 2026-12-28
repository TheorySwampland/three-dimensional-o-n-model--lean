module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant.Tree

/-! The marked product on the parts equals the weight of the glued
forest. Each edge and each root radius occurs exactly once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant

open Finset Forest
open StatisticalMechanics.PhaseDiagram (LatticeBond)

variable {I : Type} [Fintype I] [DecidableEq I] {π : Partition I}
  {t : Finset I → Tree I} {A : Finset I} {i : I} {R : ℕ} {a : ℝ}
  {x : I → LatticeBond} {r : I → ℝ}

def Tree.link (R : ℕ) (x : I → LatticeBond) (u : Tree I) (i : I) : ℝ :=
  if i = u.root then 0 else height R (gap (x i) (x (u.parent i)))

def Tree.product (R : ℕ) (a : ℝ) (x : I → LatticeBond) (u : Tree I) (A : Finset I) : ℝ :=
  Real.exp (a * ∑ i ∈ A, u.link R x i)

def mark (R : ℕ) (a d : ℝ) : ℝ := Real.exp (a * height R d)

def branch (R : ℕ) (a : ℝ) (x : I → LatticeBond) (r : I → ℝ) (u : Tree I)
    (A : Finset I) : ℝ :=
  u.product R a x A * mark R a (r u.root)

omit [Fintype I] in
theorem branch_pos (R : ℕ) (a : ℝ) (x : I → LatticeBond) (r : I → ℝ)
    (u : Tree I) (A : Finset I) : 0 < branch R a x r u A :=
  mul_pos (Real.exp_pos _) (Real.exp_pos _)

theorem Covers.edge (h : Covers π t) (hA : A ∈ π.parts) (hi : i ∈ A) :
    Forest.edge R (seed π t) (glue π t).2 x i = (t A).link R x i := by
  unfold Forest.edge Tree.link
  by_cases hs : i ∈ seed π t
  · rw [dite_eq_right (notMem_compl.mpr hs), ite_eq_left ((h.mem_seed hA hi).mp hs)]
  rw [dite_eq_left (mem_compl.mpr hs), ite_eq_right ((h.mem_seed hA hi).not.mp hs)]
  simp only [glue,π.part_eq_of_mem hA hi]

theorem Covers.branch (h : Covers π t) :
    ∏ A ∈ π.parts, branch R a x r (t A) A =
      Forest.weight R a (seed π t) (glue π t).2 x r := by
  have he : (∑ i, Forest.edge R (seed π t) (glue π t).2 x i) =
      ∑ A ∈ π.parts, ∑ i ∈ A, (t A).link R x i := by
    conv_lhs => rw [← π.biUnion_parts, sum_biUnion π.supIndep.pairwiseDisjoint]
    exact sum_congr rfl fun _ hA => sum_congr rfl fun _ hi => h.edge hA hi
  have hi : Set.InjOn (fun A => (t A).root) (π.parts : Set (Finset I)) := by
    intro A hA B hB he
    change (t A).root = (t B).root at he
    exact π.eq_of_mem_parts hA hB (h _ hA).1 (he.symm ▸ (h _ hB).1)
  have hr : ∑ i ∈ seed π t, height R (r i) =
      ∑ A ∈ π.parts, height R (r (t A).root) := sum_image hi
  unfold Forest.weight
  rw [he,hr,mul_add,Real.exp_add]
  simp only [Cumulant.branch,Tree.product,mark,prod_mul_distrib,← Real.exp_sum,← mul_sum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant
end
