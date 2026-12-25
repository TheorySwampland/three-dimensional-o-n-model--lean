module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Exchange of one element between two finite sets of the same cardinality, for a
set function satisfying the four-element inequality,
large-charge/labelexchange.md (4). -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Swap

variable {L : Type*} [DecidableEq L]

/-- The four-element inequality with an arbitrary common part. -/
def Quadruple (w : Finset L → ℝ) : Prop :=
  ∀ (R : Finset L) (a b c d : L), a ∉ R → b ∉ R → c ∉ R → d ∉ R →
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    w (insert a (insert b R)) * w (insert c (insert d R)) ≤
      w (insert a (insert c R)) * w (insert b (insert d R)) +
      w (insert a (insert d R)) * w (insert b (insert c R))

/-- The step of the induction: one element of `A` is exchanged at the best place. -/
theorem Quadruple.step {w : Finset L → ℝ} (hw : Quadruple w) {k : ℕ}
    (pos : ∀ S : Finset L, S.card = k → 0 < w S) {A B : Finset L} {i h : L} {c : ℝ} (hc : 0 ≤ c)
    (hA : A.card = k) (hB : B.card = k) (hi : i ∈ A \ B) (hh : h ∈ A \ B) (hih : i ≠ h)
    (ih : ∀ j ∈ B \ A, w (insert j (A.erase h)) * w B ≤
      c * ∑ l ∈ (B \ A).erase j,
        w (insert l ((insert j (A.erase h)).erase i)) * w (insert i (B.erase l))) :
    w A * w B ≤ 2 * c * ∑ j ∈ B \ A, w (insert j (A.erase i)) * w (insert i (B.erase j)) := by
  have card : ∀ x ∈ A, ∀ y ∉ A, (insert y (A.erase x)).card = k := by
    intro x hx y hy
    rw [Finset.card_insert_of_notMem (by grind), Finset.card_erase_of_mem hx, hA]
    have := Finset.card_pos.2 ⟨x, hx⟩
    omega
  have ne : (B \ A).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_comm (hB.trans hA.symm)]
    exact Finset.card_pos.2 ⟨i, hi⟩
  rw [Finset.mem_sdiff] at hi hh
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (B \ A)
    (fun j => w (insert j (A.erase h)) / w (insert j (A.erase i))) ne
  have hjA := (Finset.mem_sdiff.1 hj).2
  have hjB := (Finset.mem_sdiff.1 hj).1
  have pj := pos _ (card h hh.1 j hjA)
  have qj := pos _ (card i hi.1 j hjA)
  have term : ∀ l ∈ (B \ A).erase j,
      w A * w (insert l ((insert j (A.erase h)).erase i)) ≤
        2 * (w (insert j (A.erase h)) * w (insert l (A.erase i))) := by
    intro l hl
    have hlj := (Finset.mem_erase.1 hl).1
    have hl' := (Finset.mem_erase.1 hl).2
    have hlA := (Finset.mem_sdiff.1 hl').2
    have ql := pos _ (card i hi.1 l hlA)
    have m := hmax l hl'
    rw [div_le_div_iff₀ ql qj] at m
    have t := hw ((A.erase i).erase h) i h j l (by grind) (by grind) (by grind) (by grind)
      hih (by grind) (by grind) (by grind) (by grind) (Ne.symm hlj)
    have e1 : insert i (insert h ((A.erase i).erase h)) = A := by grind
    have e2 : insert j (insert l ((A.erase i).erase h)) =
      insert l ((insert j (A.erase h)).erase i) := by grind
    have e3 : insert i (insert j ((A.erase i).erase h)) = insert j (A.erase h) := by grind
    have e4 : insert h (insert l ((A.erase i).erase h)) = insert l (A.erase i) := by grind
    have e5 : insert i (insert l ((A.erase i).erase h)) = insert l (A.erase h) := by grind
    have e6 : insert h (insert j ((A.erase i).erase h)) = insert j (A.erase i) := by grind
    rw [e1, e2, e3, e4, e5, e6] at t
    linarith
  have nonneg : ∀ l ∈ B \ A, 0 ≤ w (insert l (A.erase i)) * w (insert i (B.erase l)) := by
    intro l hl
    rw [Finset.mem_sdiff] at hl
    refine mul_nonneg (pos _ (card i hi.1 l hl.2)).le (pos _ ?_).le
    rw [Finset.card_insert_of_notMem (by grind), Finset.card_erase_of_mem hl.1, hB]
    have := Finset.card_pos.2 ⟨l, hl.1⟩
    omega
  have posB : ∀ l ∈ B \ A, 0 ≤ w (insert i (B.erase l)) := by
    intro l hl
    rw [Finset.mem_sdiff] at hl
    refine (pos _ ?_).le
    rw [Finset.card_insert_of_notMem (by grind), Finset.card_erase_of_mem hl.1, hB]
    have := Finset.card_pos.2 ⟨l, hl.1⟩
    omega
  refine le_of_mul_le_mul_left ?_ pj
  calc w (insert j (A.erase h)) * (w A * w B)
      = w A * (w (insert j (A.erase h)) * w B) := by ring
    _ ≤ w A * (c * ∑ l ∈ (B \ A).erase j,
        w (insert l ((insert j (A.erase h)).erase i)) * w (insert i (B.erase l))) :=
      mul_le_mul_of_nonneg_left (ih j hj) (pos A hA).le
    _ = c * ∑ l ∈ (B \ A).erase j,
        w A * w (insert l ((insert j (A.erase h)).erase i)) * w (insert i (B.erase l)) := by
      rw [mul_left_comm, Finset.mul_sum]; simp only [mul_assoc]
    _ ≤ c * ∑ l ∈ (B \ A).erase j, 2 * (w (insert j (A.erase h)) * w (insert l (A.erase i))) *
        w (insert i (B.erase l)) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l hl => ?_) hc
      exact mul_le_mul_of_nonneg_right (term l hl) (posB l (Finset.mem_erase.1 hl).2)
    _ = w (insert j (A.erase h)) * (2 * c * ∑ l ∈ (B \ A).erase j,
        w (insert l (A.erase i)) * w (insert i (B.erase l))) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) pj.le
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        fun l hl _ => nonneg l hl

/-- Two elements in each difference. -/
theorem Quadruple.two {w : Finset L → ℝ} (hw : Quadruple w) {A B : Finset L} {i h j l : L}
    (hiA : i ∈ A) (hiB : i ∉ B) (hhA : h ∈ A) (hhB : h ∉ B) (hjA : j ∉ A) (hjB : j ∈ B)
    (hlA : l ∉ A) (hlB : l ∈ B) (hih : i ≠ h) (hjl : j ≠ l)
    (dA : ∀ z ∈ A, z ∉ B → z = i ∨ z = h) (dB : ∀ z ∈ B, z ∉ A → z = j ∨ z = l) :
    w A * w B ≤ w (insert j (A.erase i)) * w (insert i (B.erase j)) +
      w (insert l (A.erase i)) * w (insert i (B.erase l)) := by
  have t := hw (A ∩ B) i h j l (by grind) (by grind) (by grind) (by grind)
    hih (by grind) (by grind) (by grind) (by grind) hjl
  have e1 : insert i (insert h (A ∩ B)) = A := by grind
  have e2 : insert j (insert l (A ∩ B)) = B := by grind
  have e3 : insert i (insert j (A ∩ B)) = insert i (B.erase l) := by grind
  have e4 : insert h (insert l (A ∩ B)) = insert l (A.erase i) := by grind
  have e5 : insert i (insert l (A ∩ B)) = insert i (B.erase j) := by grind
  have e6 : insert h (insert j (A ∩ B)) = insert j (A.erase i) := by grind
  rw [e1, e2, e3, e4, e5, e6] at t
  linarith

/-- One element of `A` is exchanged with `B`, the constant depending only on the
number of elements in which the two sets differ. -/
theorem Quadruple.exchange {w : Finset L → ℝ} (hw : Quadruple w) {k : ℕ}
    (pos : ∀ S : Finset L, S.card = k → 0 < w S) (m : ℕ) :
    ∀ {A B : Finset L} {i : L}, A.card = k → B.card = k → (A \ B).card = m → i ∈ A \ B →
      w A * w B ≤ 2 ^ (m - 2) *
        ∑ j ∈ B \ A, w (insert j (A.erase i)) * w (insert i (B.erase j)) := by
  induction m with
  | zero =>
    intro A B i _ _ hm hi
    exact absurd hi (by rw [Finset.card_eq_zero.1 hm]; exact Finset.notMem_empty i)
  | succ m ih =>
    intro A B i hA hB hm hi
    have hm' : (B \ A).card = m + 1 := by
      rw [Finset.card_sdiff_comm (hB.trans hA.symm), hm]
    have hi' := Finset.mem_sdiff.1 hi
    rcases m with _ | _ | m
    · obtain ⟨j, hj⟩ := Finset.card_eq_one.1 hm'
      have hj' := Finset.mem_sdiff.1 (hj ▸ Finset.mem_singleton_self j : j ∈ B \ A)
      have dA : ∀ z ∈ A, z ∉ B → z = i := fun z h1 h2 =>
        Finset.card_le_one.1 hm.le z (Finset.mem_sdiff.2 ⟨h1, h2⟩) i hi
      have dB : ∀ z ∈ B, z ∉ A → z = j := fun z h1 h2 =>
        Finset.mem_singleton.1 (hj ▸ Finset.mem_sdiff.2 ⟨h1, h2⟩)
      have e1 : insert j (A.erase i) = B := by clear hj hm hm' hi ih pos; grind
      have e2 : insert i (B.erase j) = A := by clear hj hm hm' hi ih pos; grind
      rw [hj, Finset.sum_singleton, e1, e2]
      simp [mul_comm]
    · obtain ⟨h, hh⟩ := Finset.card_eq_one.1
        (show ((A \ B).erase i).card = 1 by rw [Finset.card_erase_of_mem hi, hm])
      obtain ⟨j, l, hjl, hj⟩ := Finset.card_eq_two.1 hm'
      have h1 := Finset.mem_erase.1 (hh ▸ Finset.mem_singleton_self h : h ∈ (A \ B).erase i)
      have h2 := Finset.mem_sdiff.1 h1.2
      have h3 := Finset.mem_sdiff.1 (hj ▸ Finset.mem_insert_self j {l} : j ∈ B \ A)
      have h4 := Finset.mem_sdiff.1
        (hj ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self l) : l ∈ B \ A)
      rw [hj, Finset.sum_pair hjl]
      refine (hw.two hi'.1 hi'.2 h2.1 h2.2 h3.2 h3.1 h4.2 h4.1 (Ne.symm h1.1) hjl
        (fun z h1 h2 => ?_) fun z h1 h2 => ?_).trans_eq (by simp)
      · by_contra! hz
        exact hz.2 (Finset.mem_singleton.1
          (hh ▸ Finset.mem_erase.2 ⟨hz.1, Finset.mem_sdiff.2 ⟨h1, h2⟩⟩))
      · simpa [hj] using Finset.mem_sdiff.2 ⟨h1, h2⟩
    · obtain ⟨h, hh⟩ := Finset.card_pos.1
        (show 0 < ((A \ B).erase i).card by rw [Finset.card_erase_of_mem hi, hm]; omega)
      have hhi := (Finset.mem_erase.1 hh).1
      have hh' := (Finset.mem_erase.1 hh).2
      have h2 := Finset.mem_sdiff.1 hh'
      have s := hw.step pos (c := 2 ^ m) (by positivity) hA hB hi hh' (Ne.symm hhi) ?_
      · calc _ ≤ _ := s
          _ = _ := by rw [show m + 1 + 1 + 1 - 2 = m + 1 by omega, pow_succ']
      · intro j hj
        have h3 := Finset.mem_sdiff.1 hj
        have d1 : insert j (A.erase h) \ B = (A \ B).erase h := by clear ih pos; grind
        have d2 : B \ insert j (A.erase h) = (B \ A).erase j := by clear ih pos; grind
        have r := ih (A := insert j (A.erase h)) (B := B) (i := i) ?_ hB ?_ ?_
        · rwa [d2, show m + 1 + 1 - 2 = m by omega] at r
        · have := Finset.card_pos.2 ⟨h, h2.1⟩
          rw [Finset.card_insert_of_notMem fun q => h3.2 (Finset.mem_of_mem_erase q),
            Finset.card_erase_of_mem h2.1, hA]
          omega
        · rw [d1, Finset.card_erase_of_mem hh', hm]; omega
        · rw [d1]; exact Finset.mem_erase.2 ⟨Ne.symm hhi, hi⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Swap
end
