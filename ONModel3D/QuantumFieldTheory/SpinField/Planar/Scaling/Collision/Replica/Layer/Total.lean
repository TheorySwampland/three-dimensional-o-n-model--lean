module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Definition

/-! Combine finitely many layers. Disjoint supports prevent cancellation
when taking absolute values. The row estimates are linear and need
neither disjointness nor positivity of the individual doses. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer

open Free (Dose)
open NonGaussian

variable {K : Type} {ν : State} {f : K → Dose} {s t : Finset K} {j : K}

@[simp] theorem total_empty (f : K → Dose) : total f ∅ = 0 := Finset.sum_empty

theorem total_insert [DecidableEq K] (f : K → Dose) (hj : j ∉ s) :
    total f (insert j s) = f j + total f s := Finset.sum_insert hj

theorem total_apply (f : K → Dose) (s : Finset K) (x : Site) :
    total f s x = ∑ j ∈ s, f j x := Finsupp.finsetSum_apply s f x

theorem total_nonneg (h : ∀ j, 0 ≤ f j) (s : Finset K) : 0 ≤ total f s :=
  Finset.sum_nonneg fun j _ => h j

theorem total_mono (h : ∀ j, 0 ≤ f j) (hs : s ⊆ t) : total f s ≤ total f t :=
  Finset.sum_le_sum_of_subset_of_nonneg hs fun j _ _ => h j

theorem total_ne (h : ∀ j, 0 ≤ f j) (s : Finset K) (x : Site) :
    total f s x ≠ 0 ↔ ∃ j ∈ s, f j x ≠ 0 := by
  rw [total_apply, ne_eq, Finset.sum_eq_zero_iff_of_nonneg (fun j _ => h j x)]
  push Not
  rfl

theorem total_abs (f : K → Dose) (s : Finset K)
    (hd : ∀ j k, j ≠ k → ∀ x, |f| j x ≠ 0 → |f| k x = 0) :
    |total f s| = total |f| s := by
  refine Finsupp.ext fun x => ?_
  change |total f s x| = total |f| s x
  rw [total_apply, total_apply]
  change |∑ j ∈ s, f j x| = ∑ j ∈ s, |f j x|
  by_cases he : ∃ j ∈ s, f j x ≠ 0
  · obtain ⟨i, hi, hix⟩ := he
    have hh (j) (_ : j ∈ s) (hj : j ≠ i) : |f j x| = 0 :=
      hd i j hj.symm x (abs_ne_zero.mpr hix)
    rw [Finset.sum_eq_single_of_mem i hi (fun j h hj => abs_eq_zero.mp (hh j h hj)),
      Finset.sum_eq_single_of_mem i hi hh]
  push Not at he
  rw [Finset.sum_eq_zero he, Finset.sum_eq_zero (fun j hj => abs_eq_zero.mpr (he j hj)),
    abs_zero]

theorem vacuum_pos (ν : State) (f : K → Dose) (s : Finset K) : 0 < vacuum ν f s :=
  Finset.prod_pos fun i _ => Free.mass_pos ν (f i)

@[simp] theorem vacuum_empty (ν : State) (f : K → Dose) : vacuum ν f ∅ = 1 := Finset.prod_empty

theorem vacuum_insert [DecidableEq K] (ν : State) (f : K → Dose) (hj : j ∉ s) :
    vacuum ν f (insert j s) = Free.mass ν (f j) * vacuum ν f s := Finset.prod_insert hj

theorem vacuum_abs (hν : IsFreeBoundaryState betaChi ν) (hf : Signed f) (s : Finset K) :
    vacuum ν |f| s = vacuum ν f s :=
  Finset.prod_congr rfl fun j _ => Free.mass_abs_eq hν (hf j)

theorem sum_total (f : K → Dose) (s : Finset K) (F : Site → ℝ) :
    (∑ i ∈ (total f s).support, total f s i * F i) =
      ∑ j ∈ s, ∑ i ∈ (f j).support, f j i * F i :=
  (Finsupp.sum_finsetSum_index (s := s) (g := f) (h := fun i c => c * F i)
    (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)).symm

theorem sum_total_row (ν : State) (f : K → Dose) (s : Finset K) (a : Site → ℝ) (i : Site) :
    (∑ x ∈ (total f s).support, Free.edge ν i x * total f s x * a x) =
      ∑ j ∈ s, ∑ x ∈ (f j).support, Free.edge ν i x * f j x * a x := by
  simpa only [mul_assoc, mul_left_comm _ (Free.edge ν _ _)] using
    sum_total f s (fun x => Free.edge ν i x * a x)

variable {a b : Site → ℝ} {u : K → ℝ}

private theorem total_row (h : ∀ j, Free.row ν (f j) a (u j)) (s : Finset K) :
    Free.row ν (total f s) a (∑ j ∈ s, u j) := by
  intro i
  rw [sum_total_row, Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => h j i

theorem total_cost (hc : ∀ j, Free.Cost ν (f j) a b (u j)) (s : Finset K) :
    Free.Cost ν (total f s) a b (∑ j ∈ s, u j) where
  nonneg := Finset.sum_nonneg fun j _ => (hc j).nonneg
  total := by
    simp only [mul_assoc]
    rw [sum_total f s (fun x => a x * b x)]
    exact Finset.sum_le_sum fun j _ => by simpa only [mul_assoc] using (hc j).total
  plus := total_row (fun j => (hc j).plus) s
  minus := total_row (fun j => (hc j).minus) s

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer
