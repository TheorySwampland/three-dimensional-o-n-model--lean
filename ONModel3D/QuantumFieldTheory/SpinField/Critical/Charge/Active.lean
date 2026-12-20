module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Coefficient

/-! A strictly positive direction preserves the active graph down to degree two.
Only variables present in a nonzero monomial enter the graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi

variable {ι : Type} [DecidableEq ι] {w : Poly ι} {d : ℕ}

def Joined (w : Poly ι) : Prop :=
  ∀ f : ι → ℝ,
    (∀ s, w s ≠ 0 → ∀ i ∈ s, ∀ j ∈ s, f i = f j) →
      ∃ c : ℝ, ∀ s, w s ≠ 0 → ∀ i ∈ s, f i = c

theorem Joined.linked (hw : Joined w) (hn : 0 ≤ w) (hd : Degree 2 w) : Linked (hess w) := by
  intro f hf
  obtain ⟨c,hc⟩ := hw f (by
    intro s hs i hi j hj
    by_cases h : i = j
    · rw [h]
    have hu : ({i,j} : Finset ι) = s := by
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)
      · rw [hd _ hs,Finset.card_pair h]
    apply hf
    rw [hess_apply w h,hu]
    exact lt_of_le_of_ne (hn s) (Ne.symm hs))
  refine ⟨c,?_⟩
  intro i j hij
  by_cases h : i = j
  · simp [h] at hij
  rw [hess_apply w h] at hij
  exact hc _ hij.ne' _ (Finset.mem_insert_self ..)

variable [Fintype ι] {a : ι → ℝ}

theorem Joined.diff_of_pos (hw : Joined w) (hn : 0 ≤ w) (hd : Degree d w) (h3 : 3 ≤ d)
    (ha : ∀ i, 0 < a i) : Joined (diff a w) := by
  intro f hf
  obtain ⟨c,hc⟩ := hw f (by
    intro s hs i hi j hj
    have lt : ({i,j} : Finset ι).card < s.card :=
      lt_of_le_of_lt Finset.card_le_two (by rw [hd _ hs]; exact h3)
    obtain ⟨k,hk,hk'⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk'
    have hpos : 0 < diff a w (s.erase k) := by
      apply Finset.sum_pos' (fun l _ => mul_nonneg (ha l).le (part_nonneg hn l _))
      refine ⟨k,Finset.mem_univ _,mul_pos (ha k) ?_⟩
      simpa [part,Finset.insert_erase hk] using (lt_of_le_of_ne (hn s) (Ne.symm hs) : 0 < w s)
    exact hf _ hpos.ne' _ (Finset.mem_erase.mpr ⟨Ne.symm hk'.1,hi⟩)
      _ (Finset.mem_erase.mpr ⟨Ne.symm hk'.2,hj⟩))
  refine ⟨c,?_⟩
  intro s hs i hi
  obtain ⟨k,_,hk⟩ := diff_witness hs
  exact hc _ hk _ (Finset.mem_insert_of_mem hi)

/-- The two local tests on all square-free coordinate derivatives. -/
structure Regular (d : ℕ) (w : Poly ι) : Prop where
  nonneg : 0 ≤ w
  degree : Degree d w
  quadratic : ∀ u : Finset ι, u.card + 2 = d → OnePositive (hess (cut u w))
  joined : ∀ u : Finset ι, u.card + 3 ≤ d → Joined (cut u w)

theorem Regular.hessian (hw : Regular 2 w) : OnePositive (hess w) := by
  simpa using hw.quadratic ∅ (by simp)

theorem Regular.cubic (hw : Regular d w) (u : Finset ι) (hu : u.card + 3 = d)
    (ha : ∀ i, 0 < a i) : OnePositive (hess (diff a (cut u w))) := by
  have hn := cut_nonneg hw.nonneg u
  have hd : Degree 3 (cut u w) := hw.degree.cut_of_add hu
  have hj := (hw.joined u hu.le).diff_of_pos hn hd le_rfl ha
  refine cubic_mix (fun i => hess (part i (cut u w))) ha (fun _ => hess_symm _)
    (fun i => hess_nonneg (part_nonneg hn i)) ?_
    (hj.linked (diff_nonneg hn (fun i => (ha i).le)) (hd.diff_of_succ a))
    (hess_diff _ _) (hess_part_mulVec _ _)
  intro i
  by_cases hi : i ∈ u
  · rw [part_cut_zero hi]
    intro x hx
    have hz : hess (0 : Poly ι) = 0 := by ext; simp [hess,part]
    simp [hz,form] at hx
  · rw [part_cut hi]
    exact hw.quadratic _ (by rw [Finset.card_insert_of_notMem hi]; omega)

theorem Regular.diff_pos (hw : Regular (d+1) w) (ha : ∀ i, 0 < a i) :
    Regular d (diff a w) := by
  refine ⟨diff_nonneg hw.nonneg (fun i => (ha i).le),hw.degree.diff_of_succ a,?_,?_⟩
  · intro u hu
    rw [cut_diff]
    exact hw.cubic _ (by omega) ha
  · intro u hu
    rw [cut_diff]
    exact (hw.joined u (by omega)).diff_of_pos (cut_nonneg hw.nonneg _)
      (hw.degree.cut_of_add (show u.card + (d+1-u.card) = d+1 by omega)) (by omega) ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi
end
