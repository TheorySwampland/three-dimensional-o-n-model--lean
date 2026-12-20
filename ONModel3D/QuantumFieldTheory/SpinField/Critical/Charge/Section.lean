module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Evaluation

/-! Coordinate sections and positive scalar multiples of the local signature tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi

open Matrix

variable {ι : Type} [DecidableEq ι] {w : Poly ι} {d : ℕ} {u : Finset ι} {i : ι}

theorem cut_part_erase (hi : i ∈ u) (w : Poly ι) : cut (u.erase i) (part i w) = cut u w := by
  rw [cut_part,part_cut (Finset.notMem_erase i u),Finset.insert_erase hi]

@[simp] theorem cut_zero (u : Finset ι) : cut u (0 : Poly ι) = 0 := by
  ext s
  simp [cut]

@[simp] theorem hess_zero : hess (0 : Poly ι) = 0 := by
  ext i j
  simp [hess,part]

omit [DecidableEq ι] in
theorem joined_zero : Joined (0 : Poly ι) :=
  fun _ _ => ⟨0,fun _ h => (h rfl).elim⟩

theorem cut_smul (c : ℝ) (u : Finset ι) (w : Poly ι) : cut u (c • w) = c • cut u w := by
  ext s
  by_cases h : Disjoint u s <;> simp [cut,h]

theorem hess_smul (c : ℝ) (w : Poly ι) : hess (c • w) = c • hess w := by
  ext i j
  by_cases h : i = j
  · simp [h]
  · simp [hess_apply _ h]

omit [DecidableEq ι] in
theorem Joined.smul (hw : Joined w) (c : ℝ) : Joined (c • w) := by
  by_cases hc : c = 0
  · rw [hc,zero_smul]
    exact joined_zero
  simpa [Joined,hc] using hw

variable [Fintype ι]

omit [DecidableEq ι] in
theorem onePositive_smul {A : Matrix ι ι ℝ} (h : OnePositive A) {c : ℝ} (hc : 0 ≤ c) :
    OnePositive (c • A) := by
  intro x hx y
  have he (x y) : form (c • A) x y = c * form A x y := by
    rw [form,smul_mulVec,dotProduct_smul,smul_eq_mul,form]
  rw [he] at hx
  rw [he,he,he,mul_pow,mul_mul_mul_comm,sq]
  exact mul_le_mul_of_nonneg_left (h x (pos_of_mul_pos_right hx hc) y) (mul_nonneg hc hc)

theorem onePositive_hess_zero : OnePositive (hess (0 : Poly ι)) := by
  intro x hx
  simp [form] at hx

theorem Regular.zero (d : ℕ) : Regular d (0 : Poly ι) := by
  refine ⟨le_rfl,fun _ h => (h rfl).elim,?_,?_⟩
  · intro u _
    rw [cut_zero]
    exact onePositive_hess_zero
  · intro u _
    rw [cut_zero]
    exact joined_zero

theorem Regular.smul (hw : Regular d w) {c : ℝ} (hc : 0 ≤ c) : Regular d (c • w) := by
  refine ⟨smul_nonneg hc hw.nonneg,?_,?_,?_⟩
  · exact fun s hs => hw.degree s (right_ne_zero_of_mul hs)
  · intro u hu
    rw [cut_smul,hess_smul]
    exact onePositive_smul (hw.quadratic _ hu) hc
  · intro u hu
    rw [cut_smul]
    exact (hw.joined _ hu).smul _

theorem Regular.partial_of_succ (hw : Regular (d+1) w) (i : ι) :
    Regular d (part i w) := by
  refine ⟨part_nonneg hw.nonneg i,hw.degree.part_of_succ i,?_,?_⟩
  · intro u hu
    rw [cut_part]
    by_cases hi : i ∈ u
    · rw [part_cut_zero hi]
      exact onePositive_hess_zero
    · rw [part_cut hi]
      exact hw.quadratic _ (by rw [Finset.card_insert_of_notMem hi]; omega)
  · intro u hu
    rw [cut_part]
    by_cases hi : i ∈ u
    · rw [part_cut_zero hi]
      exact joined_zero
    · rw [part_cut hi]
      exact hw.joined _ (by rw [Finset.card_insert_of_notMem hi]; omega)

theorem regular_of_parts (hn : 0 ≤ w) (hd : Degree (d+1) w)
    (hq : d+1 = 2 → OnePositive (hess w)) (hj : 3 ≤ d+1 → Joined w)
    (hp : ∀ i, Regular d (part i w)) : Regular (d+1) w := by
  refine ⟨hn,hd,?_,?_⟩
  · intro u hu
    by_cases h : u = ∅
    · subst u
      rw [cut_empty]
      exact hq (by simpa using hu.symm)
    obtain ⟨i,hi⟩ := Finset.ne_empty_iff_nonempty.mp h
    rw [← cut_part_erase hi]
    have hu' := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp h)
    exact (hp i).quadratic _ (by rw [Finset.card_erase_of_mem hi]; omega)
  · intro u hu
    by_cases h : u = ∅
    · subst u
      rw [cut_empty]
      exact hj (by simpa using hu)
    obtain ⟨i,hi⟩ := Finset.ne_empty_iff_nonempty.mp h
    rw [← cut_part_erase hi]
    have hu' := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp h)
    exact (hp i).joined _ (by rw [Finset.card_erase_of_mem hi]; omega)

theorem regular_low (hn : 0 ≤ w) (hd : Degree d w) (hl : d ≤ 1) : Regular d w :=
  ⟨hn,hd,fun _ _ => by omega,fun _ _ => by omega⟩

theorem regular_two (hn : 0 ≤ w) (hd : Degree 2 w) (hq : OnePositive (hess w)) :
    Regular 2 w := by
  refine ⟨hn,hd,?_,fun _ _ => by omega⟩
  intro u hu
  rw [Finset.card_eq_zero.mp (show u.card = 0 by omega),cut_empty]
  exact hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi
end
