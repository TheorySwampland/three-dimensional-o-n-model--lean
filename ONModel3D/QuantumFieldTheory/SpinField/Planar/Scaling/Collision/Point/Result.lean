module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Result.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Separate.Bound

/-! The designated edge estimate and weighted pairing bounds use
only separation of the two signs. Every shortened word is read from
the same stable table, with all repeated occurrences retained. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open QFTInfra.Foundation

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {P N : List (Point 2)} {a b : Point 2}

private theorem only_label (ha : a ∈ P) : [a] ⊆ P := by
  intro i hi
  rwa [List.mem_singleton.mp hi]

private theorem cross_ne (hd : P.Disjoint N) (ha : a ∈ P) (hb : b ∈ N) : a ≠ b := by
  rintro rfl
  exact hd ha hb

theorem joint_remove (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hd : (a :: P).Disjoint N) :
    joint ν z (a :: P) N ≤ ∑ j : Fin N.length,
      joint ν z [a] [N.get j] * joint ν z P (N.eraseIdx j.val) := by
  obtain ⟨A, ha, he⟩ := joint_result_on h hg hd
  rw [← he _ _ (List.Subset.refl _) (List.Subset.refl _)]
  refine (ha.remove a P N).trans_eq (Finset.sum_congr rfl fun j _ => ?_)
  exact congrArg₂ (· * ·)
    (he _ _ (only_label List.mem_cons_self) (only_label (N.get_mem j)))
    (he _ _ (List.subset_cons_of_subset _ (List.Subset.refl _)) List.eraseIdx_subset)

theorem joint_edge (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hd : (a :: P).Disjoint (b :: N)) :
    |joint ν z (a :: P) (b :: N) - joint ν z [a] [b] * joint ν z P N| ≤
      ∑ j : Fin P.length, joint ν z [P.get j] [b] * joint ν z (a :: P.eraseIdx j.val) N := by
  obtain ⟨A, ha, he⟩ := joint_result_on h hg hd
  have hp : P ⊆ a :: P := List.subset_cons_of_subset _ (List.Subset.refl _)
  have hn : N ⊆ b :: N := List.subset_cons_of_subset _ (List.Subset.refl _)
  have hh := ha.edge a b P N
  rw [Top.Edge, he _ _ (List.Subset.refl _) (List.Subset.refl _),
    he _ _ (only_label List.mem_cons_self) (only_label List.mem_cons_self), he _ _ hp hn] at hh
  refine hh.trans_eq (Finset.sum_congr rfl fun j _ => ?_)
  exact congrArg₂ (· * ·)
    (he _ _ (only_label (hp (P.get_mem j))) (only_label List.mem_cons_self))
    (he _ _ ((P.eraseIdx_sublist _).cons_cons a).subset hn)

theorem joint_weighted_bound (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hd : P.Disjoint N) (r s : Point 2 → ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hb : ∀ x ∈ P, ∀ y ∈ N, joint ν z [x] [y] ≤ r x * s y) :
    joint ν z P N ≤ (P.length.factorial : ℝ) * (P.map r).prod * (N.map s).prod := by
  obtain ⟨A, ha, he⟩ := joint_result_on h hg hd
  rw [← he P N (List.Subset.refl _) (List.Subset.refl _), ← ha.norm_eq]
  exact ha.weighted_bound P N r s hr hs fun x hx y hy =>
    (he _ _ (only_label hx) (only_label hy)).trans_le (hb x hx y hy)

theorem joint_remove_power (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hd : (a :: P).Disjoint N) :
    joint ν z (a :: P) N ≤ ∑ j : Fin N.length,
      powerKernel Δ a (N.get j) * joint ν z P (N.eraseIdx j.val) := by
  refine (joint_remove h.toRegular hg hd).trans_eq (Finset.sum_congr rfl fun j _ => ?_)
  rw [joint_pair h hg hu (cross_ne hd List.mem_cons_self (N.get_mem j))]

theorem joint_edge_power (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hd : (a :: P).Disjoint (b :: N)) :
    |joint ν z (a :: P) (b :: N) - powerKernel Δ a b * joint ν z P N| ≤
      ∑ j : Fin P.length, powerKernel Δ (P.get j) b * joint ν z (a :: P.eraseIdx j.val) N := by
  have hx (x) (hx : x ∈ a :: P) := cross_ne hd hx List.mem_cons_self
  rw [← joint_pair h hg hu (hx _ List.mem_cons_self)]
  refine (joint_edge h.toRegular hg hd).trans_eq (Finset.sum_congr rfl fun j _ => ?_)
  rw [joint_pair h hg hu (hx _ (List.mem_cons_of_mem _ (P.get_mem j)))]

theorem joint_weighted_power (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hd : P.Disjoint N)
    (r s : Point 2 → ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hb : ∀ x ∈ P, ∀ y ∈ N, powerKernel Δ x y ≤ r x * s y) :
    joint ν z P N ≤ (P.length.factorial : ℝ) * (P.map r).prod * (N.map s).prod := by
  refine joint_weighted_bound h.toRegular hg hd r s hr hs fun x hx y hy => ?_
  rw [joint_pair h hg hu (cross_ne hd hx hy)]
  exact hb x hx y hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
