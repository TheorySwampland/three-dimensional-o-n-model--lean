module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Cubic

/-! Multiaffine polynomials are represented by their square-free coefficients.
Cuts and directional derivatives act on the same finite ambient set of variables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi

open Matrix

abbrev Poly (ι : Type) := Finset ι → ℝ

variable {ι : Type} [DecidableEq ι]

def cut (u : Finset ι) (w : Poly ι) : Poly ι :=
  fun s => if Disjoint u s then w (u ∪ s) else 0

def part (i : ι) (w : Poly ι) : Poly ι :=
  fun s => if i ∈ s then 0 else w (insert i s)

def hess (w : Poly ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j => part i (part j w) ∅

variable {w : Poly ι} {u s : Finset ι} {i j : ι} {d : ℕ}

@[simp] theorem cut_empty (w : Poly ι) : cut ∅ w = w := by
  ext s
  simp [cut]

@[simp] theorem cut_singleton (i : ι) (w : Poly ι) : cut {i} w = part i w := by
  ext s
  simp [cut,part,Finset.singleton_union]

theorem cut_part (u : Finset ι) (i : ι) (w : Poly ι) :
    cut u (part i w) = part i (cut u w) := by
  ext s
  by_cases hu : i ∈ u <;> by_cases hs : i ∈ s <;>
    simp [part,cut,hu,hs,Finset.disjoint_insert_right,Finset.union_insert]

theorem part_cut (h : i ∉ u) (w : Poly ι) :
    part i (cut u w) = cut (insert i u) w := by
  ext s
  by_cases hs : i ∈ s <;> simp [part,cut,h,hs,Finset.disjoint_insert_right,
    Finset.disjoint_insert_left,Finset.insert_union,Finset.union_insert]

theorem part_cut_zero (h : i ∈ u) (w : Poly ι) : part i (cut u w) = 0 := by
  ext s
  simp [part,cut,h,Finset.disjoint_insert_right]

theorem part_comm (i j : ι) (w : Poly ι) : part i (part j w) = part j (part i w) := by
  simpa using cut_part {i} j w

theorem hess_symm (w : Poly ι) : (hess w).IsSymm :=
  Matrix.IsSymm.ext fun i j => congrFun (part_comm j i w) ∅

@[simp] theorem hess_diag (w : Poly ι) (i : ι) : hess w i i = 0 := by
  simp [hess,part]

theorem hess_apply (w : Poly ι) (h : i ≠ j) : hess w i j = w {i,j} := by
  simp [hess,part,h.symm,Finset.pair_comm j i]

theorem cut_nonneg (hw : 0 ≤ w) (u : Finset ι) : 0 ≤ cut u w := by
  intro s
  change 0 ≤ _
  unfold cut
  split
  · exact hw _
  · exact le_rfl

theorem part_nonneg (hw : 0 ≤ w) (i : ι) : 0 ≤ part i w := by
  simpa using cut_nonneg hw {i}

theorem hess_nonneg (hw : 0 ≤ w) (i j : ι) : 0 ≤ hess w i j :=
  part_nonneg (part_nonneg hw j) i ∅

def Degree (d : ℕ) (w : Poly ι) : Prop := ∀ s, w s ≠ 0 → s.card = d

theorem Degree.cut_card (hd : Degree d w) (h : cut u w s ≠ 0) : u.card + s.card = d := by
  by_cases hu : Disjoint u s
  · rw [← Finset.card_union_of_disjoint hu]
    exact hd _ (by simpa [cut,hu] using h)
  · simp [cut,hu] at h

theorem Degree.cut_of_add (hd : Degree d w) {e : ℕ} (he : u.card + e = d) :
    Degree e (cut u w) :=
  fun _ h => Nat.add_left_cancel ((hd.cut_card h).trans he.symm)

variable [Fintype ι]

def diff (a : ι → ℝ) (w : Poly ι) : Poly ι :=
  fun s => ∑ i, a i * part i w s

theorem cut_diff (u : Finset ι) (a : ι → ℝ) (w : Poly ι) :
    cut u (diff a w) = diff a (cut u w) := by
  ext s
  simp only [diff,← cut_part]
  by_cases h : Disjoint u s <;> simp [cut,h,diff]

theorem part_diff (i : ι) (a : ι → ℝ) (w : Poly ι) :
    part i (diff a w) = diff a (part i w) := by
  simpa using cut_diff {i} a w

theorem diff_comm (a b : ι → ℝ) (w : Poly ι) : diff a (diff b w) = diff b (diff a w) := by
  ext s
  simp only [diff,part_diff,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
    rw [part_comm,mul_left_comm]

theorem hess_diff (a : ι → ℝ) (w : Poly ι) (i j : ι) :
    hess (diff a w) i j = ∑ k, a k * hess (part k w) i j := by
  change part i (part j (diff a w)) ∅ = _
  rw [part_diff,part_diff,diff]
  exact Finset.sum_congr rfl fun k _ => by rw [part_comm k i,part_comm k j]; rfl

theorem hess_part_mulVec (a : ι → ℝ) (w : Poly ι) (i j : ι) :
    (hess (part i w) *ᵥ a) j = hess (diff a w) i j := by
  rw [hess_diff]
  refine Finset.sum_congr rfl fun k _ => ?_
  change part j (part k (part i w)) ∅ * a k = a k * part i (part j (part k w)) ∅
  rw [mul_comm,part_comm k i,part_comm j i]

theorem diff_nonneg {a : ι → ℝ} (hw : 0 ≤ w) (ha : 0 ≤ a) : 0 ≤ diff a w :=
  fun s => Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (part_nonneg hw i s)

theorem diff_witness {a : ι → ℝ} (h : diff a w s ≠ 0) :
    ∃ i, i ∉ s ∧ w (insert i s) ≠ 0 := by
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  by_cases hs : i ∈ s
  · simp [part,hs] at hi
  · exact ⟨i,hs,by simpa [part,hs] using right_ne_zero_of_mul hi⟩

theorem Degree.diff_of_succ (hd : Degree (d+1) w) (a : ι → ℝ) : Degree d (diff a w) := by
  intro s hs
  obtain ⟨i,hi,h⟩ := diff_witness hs
  simpa [Finset.card_insert_of_notMem hi] using hd _ h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi
end
