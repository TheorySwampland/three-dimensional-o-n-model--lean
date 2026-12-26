module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Word.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Flip
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Graph.Reading

/-! Convert vertex multiplicities into positions in a word. Erasing
one occurrence changes the count by one, and summing the mark over
positions restores precisely the multiplicity of its site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Word

open Removal (mark mark_erase)
open NonGaussian.Bridge Sector Arm StatisticalMechanics.PhaseDiagram

variable {I E : Type}

section Counts

variable [DecidableEq I]

private def counts (p : List I) (i : I) := p.count i

private theorem counts_append (p n : List I) : counts (p ++ n) = counts p + counts n :=
  funext fun _ => List.count_append

private theorem counts_one (i : I) : counts [i] = Pi.single i 1 := by
  funext j
  by_cases h : j = i
  · subst j
    simp [counts]
  · rw [counts, Pi.single_eq_of_ne h]
    exact List.count_eq_zero.mpr (by simpa using h)

private theorem counts_erase (p : List I) (i : I) :
    counts (p.erase i) = counts p - Pi.single i 1 := by
  funext j
  rw [Pi.sub_apply]
  by_cases h : j = i
  · subst j
    rw [counts, List.count_erase_self, Pi.single_eq_same]
    rfl
  · rw [counts, List.count_erase_of_ne h, Pi.single_eq_of_ne h, Nat.sub_zero]
    rfl

variable [Fintype I]

private theorem counts_total (p : List I) : total (counts p) = p.length := by
  simpa only [counts, total, Multiset.coe_count, Multiset.coe_card] using
    (Multiset.sum_count_eq_card (m := (p : Multiset I)) (fun i _ => Finset.mem_univ i))

private theorem mark_counts (p : List I) (F : I → (I → ℕ) → ℝ) :
    mark (fun i m => F i (counts m)) p =
      ∑ i, (counts p i : ℝ) * F i (counts p - Pi.single i 1) := by
  rw [mark_erase (fun i m => F i (counts m)) (fun i _ _ he => congrArg (F i) (funext he.count_eq)),
    Finset.sum_list_map_count]
  refine (Finset.sum_subset (Finset.subset_univ _) ?_).trans ?_
  · intro i _ hi
    rw [List.count_eq_zero.mpr (fun h => hi (List.mem_toFinset.mpr h)), zero_smul]
  · simp only [counts_erase, nsmul_eq_mul]
    rfl

end Counts

variable [Fintype I] [Fintype E] (g : NonGaussian.Bridge.Graph I E)

/-- Unit-radius word on the finite graph. -/
def onGraph : Stable.Data I := fun p n =>
  (XY.fourier g.charge g.coupling (labels p / labels n) : ℂ)

variable [DecidableEq I]

private theorem onGraph_re (p n : List I) :
    (onGraph g p n).re = residual g 1 (counts p) (counts n) := by
  rw [residual_one, onGraph, Complex.ofReal_re, ← Replica.labels_count, ← Replica.labels_count]
  rfl

private theorem loss_counts (p n a b : List I) :
    loss (onGraph g) p n a b = cross g 1 (counts p) (counts n) (counts a) (counts b) := by
  let F (i : I) (m : I → ℕ) (j : I) (l : I → ℕ) :=
    response g 1 i j * residual g 1 (m + counts a) (counts n + l)
  simp only [loss, onGraph_re, counts_one, counts_append, residual_single]
  refine (mark_counts p (fun i m => mark (fun j l => F i m j (counts l)) b)).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mark_counts b (F i _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold F
  ac_rfl

omit [DecidableEq I] in
theorem finite (p n a b : List I) (he : a.length = b.length) :
    Bound (onGraph g) p n a b := by
  classical
  have ht : total (counts a) = total (counts b) := by rw [counts_total, counts_total, he]
  constructor <;> simp only [loss_counts, onGraph_re, counts_append]
  · exact balanced g zero_le_one ht
  · exact reverse g _ _ ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Word
end
