module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Mixed
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Evaluation of square-free coefficient arrays and the directional Euler identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi

variable {ι : Type} [DecidableEq ι] [Fintype ι]
variable {w : Poly ι} {x y : ι → ℝ} {d : ℕ}

def value (w : Poly ι) (x : ι → ℝ) : ℝ := ∑ s : Finset ι, w s * ∏ i ∈ s, x i

omit [DecidableEq ι] in
theorem value_nonneg (hw : 0 ≤ w) (hx : 0 ≤ x) : 0 ≤ value w x :=
  Finset.sum_nonneg fun s _ => mul_nonneg (hw s) (Finset.prod_nonneg fun i _ => hx i)

omit [DecidableEq ι] in
theorem value_mono (hw : 0 ≤ w) (hx : 0 ≤ x) (hy : x ≤ y) : value w x ≤ value w y :=
  Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun i _ => hx i) (fun i _ => hy i)) (hw s)

theorem value_part (w : Poly ι) (x : ι → ℝ) (i : ι) :
    value (part i w) x = ∑ s : Finset ι, if i ∈ s then w s * ∏ j ∈ s.erase i, x j else 0 := by
  have he (s : Finset ι) : part i w s * ∏ j ∈ s, x j =
      if i ∉ s then w (insert i s) * ∏ j ∈ s, x j else 0 := by
    by_cases h : i ∈ s <;> simp [part,h]
  simp only [value,he,← Finset.sum_filter]
  refine Finset.sum_bij' (fun s _ => insert i s) (fun s _ => s.erase i) ?_ ?_ ?_ ?_ ?_
  · simp
  · simp
  · intro s hs
    exact Finset.erase_insert (Finset.mem_filter.mp hs).2
  · intro s hs
    exact Finset.insert_erase (Finset.mem_filter.mp hs).2
  · intro s hs
    rw [Finset.erase_insert (Finset.mem_filter.mp hs).2]

theorem value_diff (w : Poly ι) (x a : ι → ℝ) :
    value (diff a w) x = ∑ i, a i * value (part i w) x := by
  simp only [value,diff,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum,mul_assoc]

theorem value_diff_prod (w : Poly ι) (x a : ι → ℝ) :
    value (diff a w) x = ∑ s : Finset ι, w s * ∑ i ∈ s, (∏ j ∈ s.erase i, x j) * a i := by
  simp only [value_diff,value_part,Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_ite_mem,Finset.univ_inter]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem Degree.euler (hw : Degree d w) (x : ι → ℝ) :
    value (diff x w) x = d * value w x := by
  rw [value_diff_prod,value,Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : w s = 0
  · simp [hs]
  have he : (∑ i ∈ s, (∏ j ∈ s.erase i, x j) * x i) = ∑ _i ∈ s, ∏ j ∈ s, x j :=
    Finset.sum_congr rfl fun _ hi => Finset.prod_erase_mul s x hi
  rw [he,Finset.sum_const,hw s hs,nsmul_eq_mul]
  ring

omit [DecidableEq ι] in
theorem Degree.value_zero (hw : Degree 0 w) (x : ι → ℝ) : value w x = w ∅ := by
  rw [value,Finset.sum_eq_single ∅]
  · simp
  · intro s _ hs
    have hz : w s = 0 := by
      by_contra h
      exact hs (Finset.card_eq_zero.mp (hw s h))
    simp [hz]
  · simp

omit [Fintype ι] in
theorem Degree.part_of_succ (hw : Degree (d+1) w) (i : ι) : Degree d (part i w) := by
  simpa using hw.cut_of_add (u := {i}) (e := d) (by simp [Nat.add_comm])

theorem Degree.mix_replicate (hw : Degree d w) (x : ι → ℝ) :
    mix (List.replicate d x) w ∅ = (d.factorial : ℝ) * value w x := by
  induction d generalizing w with
  | zero => simp [hw.value_zero]
  | succ n ih =>
    rw [List.replicate_succ,mix_cons,← mix_diff,ih (hw.diff_of_succ x),hw.euler,Nat.factorial_succ]
    push_cast
    ring

theorem value_deriv (w : Poly ι) (r a : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => value w (r + u • a)) (value (diff a w) (r + t • a)) t := by
  rw [value_diff_prod]
  apply HasDerivAt.fun_sum
  intro s _
  apply HasDerivAt.const_mul
  refine HasDerivAt.fun_finsetProd (f := fun i u => (r + u • a) i) (f' := a) ?_
  intro i _
  simpa using (((hasDerivAt_id' t).mul_const (a i)).const_add (r i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi
end
