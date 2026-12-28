module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Shell

/-! Remove one magnetic window at a time. At the final step, the comparison
is with the full window. Consequently the innermost factor includes the
sites exactly at the tensor center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace ContDiff

/-- Remaining radial cutoff after refining the center exclusion once. -/
def innerCut (j : ℕ) (bottom : Bool) (v : Point 2) : ℝ :=
  if bottom then 1 else radialCut (j+1) v

/-- The radial weight of the active near leg. -/
def shellCut (j : ℕ) (bottom : Bool) (v : Point 2) : ℝ :=
  innerCut j bottom v - radialCut j v

/-- The first m windows have been refined, all others retain the old cut. -/
def stagedCut {n : ℕ} (j : ℕ) (bottom : Bool) (m : ℕ) (i : Fin n) (v : Point 2) : ℝ :=
  if i.val < m then innerCut j bottom v else radialCut j v

def stagedMask (n j : ℕ) (bottom : Bool) (m : ℕ) (v : Config 2 (n+1)) : ℝ :=
  ∏ i : Fin n, stagedCut j bottom m i (v 0 - v i.succ)

/-- All legs factorize before taking the lattice sum. -/
def legCut {n : ℕ} (j : ℕ) (bottom : Bool) (i k : Fin n) (v : Point 2) : ℝ :=
  if k = i then shellCut j bottom v else stagedCut j bottom i.val k v

def legMask {n : ℕ} (j : ℕ) (bottom : Bool) (i : Fin n) (v : Config 2 (n+1)) : ℝ :=
  ∏ k : Fin n, legCut j bottom i k (v 0 - v k.succ)

theorem stagedMask_zero (n j : ℕ) (bottom : Bool) :
    stagedMask n j bottom 0 = centerMask n j := by
  funext v
  simp [stagedMask, stagedCut, centerMask]

theorem stagedMask_top (n j : ℕ) (bottom : Bool) :
    stagedMask n j bottom n = if bottom then fun _ => 1 else centerMask n (j+1) := by
  funext v
  cases bottom <;> simp [stagedMask, stagedCut, centerMask, innerCut]

theorem legMask_sub {n : ℕ} (j : ℕ) (bottom : Bool) (i : Fin n) :
    legMask j bottom i =
      fun v => stagedMask n j bottom (i.val+1) v - stagedMask n j bottom i.val v := by
  funext v
  let g (k : Fin n) := v 0 - v k.succ
  let P := ∏ k ∈ Finset.univ.erase i, stagedCut j bottom i.val k (g k)
  have hp : ∏ k ∈ Finset.univ.erase i, legCut j bottom i k (g k) = P :=
    Finset.prod_congr rfl fun _ hk => ite_eq_right (Finset.mem_erase.mp hk).1
  have hq : ∏ k ∈ Finset.univ.erase i, stagedCut j bottom (i.val+1) k (g k) = P := by
    refine Finset.prod_congr rfl fun k hk => ?_
    have hne := (Finset.mem_erase.mp hk).1
    have he : k.val < i.val + 1 ↔ k.val < i.val := by omega
    simp only [stagedCut, he]
  unfold legMask stagedMask
  rw [← Finset.mul_prod_erase _ (fun k => legCut j bottom i k (g k)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun k => stagedCut j bottom (i.val+1) k (g k))
      (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun k => stagedCut j bottom i.val k (g k)) (Finset.mem_univ i),
    hp, hq, ← sub_mul]
  exact congrArg (· * P) (by simp [stagedCut, legCut, shellCut])

theorem legMask_sum {n : ℕ} (j : ℕ) (bottom : Bool) (v : Config 2 (n+1)) :
    ∑ i : Fin n, legMask j bottom i v =
      (if bottom then 1 else centerMask n (j+1) v) - centerMask n j v := by
  let F (m : ℕ) := stagedMask n j bottom m v
  simp only [legMask_sub]
  rw [Fin.sum_univ_eq_sum_range (fun m => F (m+1) - F m),
    Finset.sum_range_sub F]
  simp only [F, stagedMask_top, stagedMask_zero]
  cases bottom <;> rfl

theorem innerCut_mem_Icc (j : ℕ) (bottom : Bool) (v : Point 2) :
    innerCut j bottom v ∈ Set.Icc (0 : ℝ) 1 := by
  cases bottom
  · exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · exact ⟨zero_le_one, le_rfl⟩

theorem shellCut_mem_Icc (j : ℕ) (bottom : Bool) (v : Point 2) :
    shellCut j bottom v ∈ Set.Icc (0 : ℝ) 1 := by
  have hp : 0 ≤ radialCut j v := Real.smoothTransition.nonneg _
  refine ⟨sub_nonneg.mpr ?_, (sub_le_self _ hp).trans (innerCut_mem_Icc j bottom v).2⟩
  cases bottom
  · exact radialCut_mono v (Nat.le_succ _)
  · exact Real.smoothTransition.le_one _

theorem legCut_mem_Icc {n : ℕ} (j : ℕ) (bottom : Bool) (i k : Fin n) (v : Point 2) :
    legCut j bottom i k v ∈ Set.Icc (0 : ℝ) 1 := by
  unfold legCut stagedCut
  split_ifs
  · exact shellCut_mem_Icc _ _ _
  · exact innerCut_mem_Icc _ _ _
  · exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem radialCut_zero_of_le {j : ℕ} {v : Point 2} (hv : radius v ≤ shellSize j) :
    radialCut j v = 0 := by
  rw [shellSize, one_div_pow, le_div_iff₀' (by positivity)] at hv
  apply Real.smoothTransition.zero_of_nonpos
  rw [sub_nonpos, ← mul_pow]
  have hp : 0 ≤ radius v := Real.sqrt_nonneg _
  exact (pow_le_pow_left₀ (by positivity) hv 2).trans_eq (one_pow _)

theorem radialCut_one_of_le {j : ℕ} {v : Point 2} (hv : 2 * shellSize j ≤ radius v) :
    radialCut j v = 1 := by
  rw [shellSize, one_div_pow, ← mul_div_assoc, mul_one,
    div_le_iff₀' (by positivity)] at hv
  apply Real.smoothTransition.one_of_one_le
  rw [← mul_pow]
  nlinarith only [hv]

theorem shellCut_near {j : ℕ} {bottom : Bool} {v : Point 2} (h : shellCut j bottom v ≠ 0) :
    radius v < 2 * shellSize j := by
  by_contra! hh
  apply h
  rw [shellCut, radialCut_one_of_le hh]
  cases bottom
  · have h' := (mul_le_mul_of_nonneg_left (shellSize_anti (Nat.le_succ j)) zero_le_two).trans hh
    simp only [innerCut, Bool.false_eq_true, ite_false, radialCut_one_of_le h', sub_self]
  · simp [innerCut]

theorem legCut_far {n j : ℕ} {i k : Fin n} {v : Point 2}
    (h : legCut j false i k v ≠ 0) : shellSize (j+1) < radius v := by
  by_contra! hh
  have h₀ := radialCut_zero_of_le (hh.trans (shellSize_anti (Nat.le_succ j)))
  have h₁ := radialCut_zero_of_le hh
  exact h (by simp [legCut, stagedCut, shellCut, innerCut, h₀, h₁])

theorem legCut_near {n j : ℕ} {bottom : Bool} {i : Fin n} {v : Point 2}
    (h : legCut j bottom i i v ≠ 0) : radius v < 2 * shellSize j :=
  shellCut_near (by simpa only [legCut, ite_true] using h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
