module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Mayer.Norm

/-! A monomial supported on `v` contributes only at `v`, including when
`v` is empty. Multiplying two such monomials takes the union of their
supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Mayer

open Gas (difference)
open Finset
open scoped Classical

variable {I : Type*} {r : I → ℝ}

def spike (v : Finset I) (c : ℂ) (t : Finset I) := if v ⊆ t then c else 0

theorem spike_same (v : Finset I) (c : ℂ) : difference (spike v c) v = c := by
  unfold difference
  rw [sum_eq_single_of_mem v (mem_powerset.mpr Subset.rfl)]
  · simp [spike]
  intro t ht hne
  have hv : ¬v ⊆ t := fun h => hne (Subset.antisymm (mem_powerset.mp ht) h)
  rw [spike, ite_eq_right hv, mul_zero]

theorem spike_other {t v : Finset I} (c : ℂ) (hne : t ≠ v) :
    difference (spike v c) t = 0 := by
  by_cases hv : v ⊆ t
  · obtain ⟨i,hi,hout⟩ := not_subset.mp (show ¬t ⊆ v from fun h => hne (Subset.antisymm h hv))
    exact Gas.difference.irrelevant _ hi (fun u _ => by simp only [spike,
      subset_insert_iff_of_notMem hout])
  · refine sum_eq_zero fun u hu => ?_
    have he : ¬v ⊆ u := fun h => hv (h.trans (mem_powerset.mp hu))
    rw [spike,ite_eq_right he,mul_zero]

theorem mass_spike {v s : Finset I} (hv : v ⊆ s) (c : ℂ) :
    mass r s (spike v c) = weight r v * ‖c‖ := by
  unfold mass
  rw [sum_eq_single_of_mem v (mem_powerset.mpr hv)]
  · rw [spike_same]
  intro t _ hn
  rw [spike_other c hn,norm_zero,mul_zero]

theorem mass_const (r : I → ℝ) (s : Finset I) (c : ℂ) :
    mass r s (fun _ => c) = ‖c‖ := by
  have h : spike (∅ : Finset I) c = fun _ => c := by funext t; simp [spike]
  simpa [h,weight] using mass_spike (r := r) (empty_subset s) c

theorem combine (v w t : Finset I) (a b : ℂ) :
    spike v a t * spike w b t = spike (v ∪ w) (a*b) t := by
  by_cases hv : v ⊆ t <;> by_cases hw : w ⊆ t <;> simp [spike,union_subset_iff,hv,hw]

theorem weight_union (hr : ∀ i, 1 ≤ r i) (v w : Finset I) :
    weight r (v ∪ w) ≤ weight r v * weight r w :=
  (le_mul_of_one_le_right (nonnegative hr _) (one_le hr (v ∩ w))).trans_eq prod_union_inter

theorem expansion (f : Finset I → ℂ) {s t : Finset I} (ht : t ⊆ s) :
    f t = ∑ v ∈ s.powerset, spike v (difference f v) t := by
  have he : s.powerset.filter (· ⊆ t) = t.powerset := by
    ext v
    rw [mem_filter, mem_powerset, mem_powerset]
    exact ⟨And.right,fun h => ⟨h.trans ht,h⟩⟩
  simp only [spike, ← sum_filter, he, Gas.difference.total]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Mayer
