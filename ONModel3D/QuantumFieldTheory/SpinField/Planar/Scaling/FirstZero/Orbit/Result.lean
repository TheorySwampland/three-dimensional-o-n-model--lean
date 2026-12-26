module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Result.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Separate.Bound

/-! The designated edge estimate and weighted pairing bounds use
only separation of the two signs. Every shortened word is read from
the same stable table, with all repeated occurrences retained. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit

open Collision QFTInfra.Foundation
open Return (Tail)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ} {U : Tail}
    {P N : List (Point 2)} {a b : Point 2}

private theorem only_label (ha : a ∈ P) : [a] ⊆ P := by
  intro i hi
  rwa [List.mem_singleton.mp hi]

private theorem cross_ne (hd : P.Disjoint N) (ha : a ∈ P) (hb : b ∈ N) : a ≠ b := by
  rintro rfl
  exact hd ha hb

theorem joint_remove_sep (U : Tail) (h : SeparatedBound ν z)
    (hd : (a :: P).Disjoint N) :
    joint U ν z (a :: P) N ≤ ∑ j : Fin N.length,
      joint U ν z [a] [N.get j] * joint U ν z P (N.eraseIdx j.val) := by
  obtain ⟨A, ha, he⟩ := joint_result_on_sep U h hd
  rw [← he _ _ (List.Subset.refl _) (List.Subset.refl _)]
  refine (ha.remove a P N).trans_eq (Finset.sum_congr rfl fun j _ => ?_)
  exact congrArg₂ (· * ·)
    (he _ _ (only_label List.mem_cons_self) (only_label (N.get_mem j)))
    (he _ _ (List.subset_cons_of_subset _ (List.Subset.refl _)) List.eraseIdx_subset)

theorem joint_edge_sep (U : Tail) (h : SeparatedBound ν z)
    (hd : (a :: P).Disjoint (b :: N)) :
    |joint U ν z (a :: P) (b :: N) - joint U ν z [a] [b] * joint U ν z P N| ≤
      ∑ j : Fin P.length, joint U ν z [P.get j] [b] * joint U ν z (a :: P.eraseIdx j.val) N := by
  obtain ⟨A, ha, he⟩ := joint_result_on_sep U h hd
  have hp : P ⊆ a :: P := List.subset_cons_of_subset _ (List.Subset.refl _)
  have hn : N ⊆ b :: N := List.subset_cons_of_subset _ (List.Subset.refl _)
  have hh := ha.edge a b P N
  rw [Top.Edge, he _ _ (List.Subset.refl _) (List.Subset.refl _),
    he _ _ (only_label List.mem_cons_self) (only_label List.mem_cons_self), he _ _ hp hn] at hh
  refine hh.trans_eq (Finset.sum_congr rfl fun j _ => ?_)
  exact congrArg₂ (· * ·)
    (he _ _ (only_label (hp (P.get_mem j))) (only_label List.mem_cons_self))
    (he _ _ ((P.eraseIdx_sublist _).cons_cons a).subset hn)

theorem joint_weighted_bound_sep (U : Tail) (h : SeparatedBound ν z)
    (hd : P.Disjoint N) (r s : Point 2 → ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hb : ∀ x ∈ P, ∀ y ∈ N, joint U ν z [x] [y] ≤ r x * s y) :
    joint U ν z P N ≤ (P.length.factorial : ℝ) * (P.map r).prod * (N.map s).prod := by
  obtain ⟨A, ha, he⟩ := joint_result_on_sep U h hd
  rw [← he P N (List.Subset.refl _) (List.Subset.refl _), ← ha.norm_eq]
  exact ha.weighted_bound P N r s hr hs fun x hx y hy =>
    (he _ _ (only_label hx) (only_label hy)).trans_le (hb x hx y hy)

private theorem joint_remove_with {G : Point 2 → Point 2 → ℝ} (h : SeparatedBound ν z)
    (he : ∀ {x y : Point 2}, x ≠ y → joint U ν z [x] [y] = G x y)
    (hd : (a :: P).Disjoint N) :
    joint U ν z (a :: P) N ≤ ∑ j : Fin N.length,
      G a (N.get j) * joint U ν z P (N.eraseIdx j.val) := by
  refine (joint_remove_sep U h hd).trans_eq (Finset.sum_congr rfl fun j _ => ?_)
  rw [he (cross_ne hd List.mem_cons_self (N.get_mem j))]

private theorem joint_edge_with {G : Point 2 → Point 2 → ℝ} (h : SeparatedBound ν z)
    (he : ∀ {x y : Point 2}, x ≠ y → joint U ν z [x] [y] = G x y)
    (hd : (a :: P).Disjoint (b :: N)) :
    |joint U ν z (a :: P) (b :: N) - G a b * joint U ν z P N| ≤
      ∑ j : Fin P.length, G (P.get j) b * joint U ν z (a :: P.eraseIdx j.val) N := by
  have hx (x) (hx : x ∈ a :: P) := cross_ne hd hx List.mem_cons_self
  rw [← he (hx _ List.mem_cons_self)]
  refine (joint_edge_sep U h hd).trans_eq (Finset.sum_congr rfl fun j _ => ?_)
  rw [he (hx _ (List.mem_cons_of_mem _ (P.get_mem j)))]

private theorem joint_weighted_with {G : Point 2 → Point 2 → ℝ} (h : SeparatedBound ν z)
    (he : ∀ {x y : Point 2}, x ≠ y → joint U ν z [x] [y] = G x y)
    (hd : P.Disjoint N)
    (r s : Point 2 → ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hb : ∀ x ∈ P, ∀ y ∈ N, G x y ≤ r x * s y) :
    joint U ν z P N ≤ (P.length.factorial : ℝ) * (P.map r).prod * (N.map s).prod := by
  refine joint_weighted_bound_sep U h hd r s hr hs fun x hx y hy => ?_
  rw [he (cross_ne hd hx hy)]
  exact hb x hx y hy

theorem joint_remove_power_sep (h : Snapshot ν S z μ U)
    (hd : (a :: P).Disjoint N) :
    joint U ν z (a :: P) N ≤ ∑ j : Fin N.length,
      reading μ 1 a (N.get j) * joint U ν z P (N.eraseIdx j.val) :=
  joint_remove_with h.toSeparatedBound (fun hxy => joint_pair_sep h hxy) hd

theorem joint_edge_power_sep (h : Snapshot ν S z μ U)
    (hd : (a :: P).Disjoint (b :: N)) :
    |joint U ν z (a :: P) (b :: N) - reading μ 1 a b * joint U ν z P N| ≤
      ∑ j : Fin P.length, reading μ 1 (P.get j) b * joint U ν z (a :: P.eraseIdx j.val) N :=
  joint_edge_with h.toSeparatedBound (fun hxy => joint_pair_sep h hxy) hd

theorem joint_weighted_power_sep (h : Snapshot ν S z μ U)
    (hd : P.Disjoint N)
    (r s : Point 2 → ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hb : ∀ x ∈ P, ∀ y ∈ N, reading μ 1 x y ≤ r x * s y) :
    joint U ν z P N ≤ (P.length.factorial : ℝ) * (P.map r).prod * (N.map s).prod :=
  joint_weighted_with h.toSeparatedBound (fun hxy => joint_pair_sep h hxy) hd r s hr hs hb

theorem joint_remove (U : Tail) (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hd : (a :: P).Disjoint N) :
    joint U ν z (a :: P) N ≤ ∑ j : Fin N.length,
      joint U ν z [a] [N.get j] * joint U ν z P (N.eraseIdx j.val) := by
  have _ := hg
  exact joint_remove_sep U h.separated hd

theorem joint_edge (U : Tail) (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hd : (a :: P).Disjoint (b :: N)) :
    |joint U ν z (a :: P) (b :: N) - joint U ν z [a] [b] * joint U ν z P N| ≤
      ∑ j : Fin P.length, joint U ν z [P.get j] [b] * joint U ν z (a :: P.eraseIdx j.val) N := by
  have _ := hg
  exact joint_edge_sep U h.separated hd

theorem joint_weighted_bound (U : Tail) (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hd : P.Disjoint N) (r s : Point 2 → ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hb : ∀ x ∈ P, ∀ y ∈ N, joint U ν z [x] [y] ≤ r x * s y) :
    joint U ν z P N ≤ (P.length.factorial : ℝ) * (P.map r).prod * (N.map s).prod := by
  have _ := hg
  exact joint_weighted_bound_sep U h.separated hd r s hr hs hb

theorem joint_remove_power (h : Sample ν S z μ Δ U)
    (hd : (a :: P).Disjoint N) :
    joint U ν z (a :: P) N ≤ ∑ j : Fin N.length,
      powerKernel Δ a (N.get j) * joint U ν z P (N.eraseIdx j.val) :=
  joint_remove_with h.toRegular.separated (fun hxy => joint_pair h hxy) hd

theorem joint_edge_power (h : Sample ν S z μ Δ U)
    (hd : (a :: P).Disjoint (b :: N)) :
    |joint U ν z (a :: P) (b :: N) - powerKernel Δ a b * joint U ν z P N| ≤
      ∑ j : Fin P.length, powerKernel Δ (P.get j) b * joint U ν z (a :: P.eraseIdx j.val) N :=
  joint_edge_with h.toRegular.separated (fun hxy => joint_pair h hxy) hd

theorem joint_weighted_power (h : Sample ν S z μ Δ U)
    (hd : P.Disjoint N)
    (r s : Point 2 → ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hb : ∀ x ∈ P, ∀ y ∈ N, powerKernel Δ x y ≤ r x * s y) :
    joint U ν z P N ≤ (P.length.factorial : ℝ) * (P.map r).prod * (N.map s).prod :=
  joint_weighted_with h.toRegular.separated (fun hxy => joint_pair h hxy) hd r s hr hs hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit
