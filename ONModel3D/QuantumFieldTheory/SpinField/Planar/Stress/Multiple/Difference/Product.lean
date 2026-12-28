module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Difference.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Summation.Domination
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Summation.Uniform

/-!
# Ordering the shifts in the product polynomial

Separate the zero exponents, one per axis. All remaining factors
have geometric inverses, so their removal preserves domination.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Difference

open Filter
open scoped Topology

variable {ι U E : Type*} [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

def product (s : ι → Finset ℝ) (a : List ι) : List (ι × ℝ) :=
  a.flatMap fun i => factors i (s i).toList

def stable (s : ι → Finset ℝ) (a : List ι) : List (ι × ℝ) :=
  a.flatMap fun i => factors i ((s i).toList.erase 0)

theorem axis_last {a : List ι} {i : ι} (hi : i ∈ a) (s : ι → Finset ℝ) :
    (product s a).Perm (product s (a.erase i) ++ factors i (s i).toList) := by
  have h := (List.perm_cons_erase hi).flatMap_right (fun j => factors j (s j).toList)
  rw [List.flatMap_cons] at h
  exact h.trans List.perm_append_comm

theorem other_axes {a : List ι} {i : ι} (hi : i ∈ a) (ha : a.Nodup)
    (s : ι → Finset ℝ) : ∀ z ∈ product s (a.erase i), z.1 ≠ i := by
  have hn := (List.nodup_cons.mp ((List.perm_cons_erase hi).nodup_iff.mp ha)).1
  intro z hz
  obtain ⟨j, hj, hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp hz
  exact fun he => hn ((show j = i from he) ▸ hj)

omit [DecidableEq ι] in
theorem zero_last (s : ι → Finset ℝ) (a : List ι) (hz : ∀ i, 0 ∈ s i) :
    (product s a).Perm (stable s a ++ a.map (fun i => (i,(1:ℝ)))) := by
  refine (List.Perm.flatMap_left a ?_).trans
    ((List.map_append_flatMap_perm a (fun i => (i,(1:ℝ)))
      (fun i => factors i ((s i).toList.erase 0))).symm.trans List.perm_append_comm)
  intro i _
  have h := (List.perm_cons_erase (Finset.mem_toList.mpr (hz i))).map
    (fun d => (i, (2 : ℝ) ^ (-d)))
  simpa only [factors, List.map_cons, neg_zero, Real.rpow_zero] using h

omit [DecidableEq ι] in
theorem stable_lt (s : ι → Finset ℝ) (a : List ι) (hz : ∀ i, 0 ∈ s i)
    (hs : ∀ i, ∀ d ∈ s i, 0 ≤ d) : ∀ z ∈ stable s a, 0 ≤ z.2 ∧ z.2 < 1 := by
  intro z hz'
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hz'
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hi
  have h := List.perm_cons_erase (Finset.mem_toList.mpr (hz i))
  have hd' := hs i d (Finset.mem_toList.mp (h.symm.subset (List.mem_cons_of_mem 0 hd)))
  have hn : 0 ∉ (s i).toList.erase 0 :=
    (List.nodup_cons.mp (h.nodup_iff.mp (Finset.nodup_toList _))).1
  have hp : 0 < d := hd'.lt_of_ne (fun he => hn (he.symm ▸ hd))
  exact ⟨Real.rpow_nonneg (by norm_num) _,
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hp)⟩

theorem uniform_of_product [Fintype ι] [CompleteSpace E]
    {s : ι → Finset ℝ} {f : (ι → ℕ) → U → E}
    (a : List ι) (ha : a.Nodup) (hall : ∀ i, i ∈ a)
    (hz : ∀ i, 0 ∈ s i) (hs : ∀ i, ∀ d ∈ s i, 0 ≤ d)
    (h : Summation.Dominated (Summation.applyList (product s a) f)) :
    ∃ g, TendstoUniformly f g atTop := by
  rw [Summation.applyList_perm (zero_last s a hz), Summation.applyList_append] at h
  exact Summation.uniform_limit a ha hall
    (Summation.dominated_of_applyList _ (stable_lt s a hz hs) h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Difference
end
