module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Swap.Choice
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Swap.Set
public import Mathlib.Tactic.FieldSimp

/-! Two interchangeable elements of a finite set are exchanged together,
large-charge/labelexchange.md (5). -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Swap

variable {L : Type*} [DecidableEq L]

theorem insert_erase_sdiff {A B : Finset L} {i j : L} (dis : ∀ z ∈ B, z ∉ A) (hj : j ∈ B) :
    insert j (A.erase i) \ B = A.erase i := by grind

theorem sdiff_insert_erase {A B : Finset L} {i j : L} (dis : ∀ z ∈ B, z ∉ A) :
    B \ insert j (A.erase i) = B.erase j := by grind

theorem insert_erase_three {B : Finset L} {i j l r : L} (hl : l ∈ B) (jl : j ≠ l) (lr : l ≠ r) :
    insert l (insert i (((B.erase j).erase l).erase r)) = insert i ((B.erase j).erase r) := by
  grind

/-- The two interchangeable elements `i` and `h` of `A` are exchanged with two elements of `B`. -/
theorem Quadruple.double {w : Finset L → ℝ} (hw : Quadruple w) {k : ℕ}
    (pos : ∀ S : Finset L, S.card = k → 0 < w S) {A B : Finset L} {i h : L}
    (hA : A.card = k) (hB : B.card = k) (hAB : Disjoint A B) (hi : i ∈ A) (hh : h ∈ A)
    (hih : i ≠ h) (sym : ∀ S : Finset L, i ∈ S → h ∉ S → w (insert h (S.erase i)) = w S) :
    ∃ j ∈ B, ∃ l ∈ B, j ≠ l ∧ w A * w B ≤ 4 * (2 ^ (k - 3) * k) ^ 2 *
      (w (insert j (insert l ((A.erase i).erase h))) *
        w (insert i (insert h ((B.erase j).erase l)))) := by
  have dis : ∀ z ∈ B, z ∉ A := fun z h1 h2 => Finset.disjoint_left.1 hAB h2 h1
  have hiB : i ∉ B := fun q => dis i q hi
  have hhB : h ∉ B := fun q => dis h q hh
  have cardA : ∀ x ∈ A, ∀ y ∈ B, (insert y (A.erase x)).card = k := by
    intro x hx y hy
    rw [Finset.card_insert_of_notMem fun q => dis y hy (Finset.mem_of_mem_erase q),
      Finset.card_erase_of_mem hx, hA]
    have := Finset.card_pos.2 ⟨x, hx⟩
    omega
  have cardB : ∀ y ∈ B, (insert i (B.erase y)).card = k := by
    intro y hy
    rw [Finset.card_insert_of_notMem fun q => hiB (Finset.mem_of_mem_erase q),
      Finset.card_erase_of_mem hy, hB]
    have := Finset.card_pos.2 ⟨y, hy⟩
    omega
  have cardP : ∀ j ∈ B, ∀ l ∈ B, j ≠ l →
      (insert j (insert l ((A.erase i).erase h))).card = k := by
    intro j hj l hl hjl
    have hlh : l ≠ h := fun e => dis l hl (e ▸ hh)
    have hjA := dis j hj
    rw [← Finset.erase_insert_of_ne hlh,
      Finset.card_insert_of_notMem (by simp [hjl, hjA]),
      Finset.card_erase_of_mem (by simp [hh, hih.symm]), cardA i hi l hl]
    have := Finset.card_pos.2 ⟨i, hi⟩
    omega
  have cardQ : ∀ j ∈ B, ∀ l ∈ B, j ≠ l →
      (insert i (insert h ((B.erase j).erase l))).card = k := by
    intro j hj l hl hjl
    have hil : i ≠ l := fun e => hiB (e ▸ hl)
    rw [Finset.insert_comm, ← Finset.erase_insert_of_ne hil,
      Finset.card_insert_of_notMem (by simp [hih.symm, hhB]),
      Finset.card_erase_of_mem (by simp [hl, hjl.symm]), cardB j hj]
    have := Finset.card_pos.2 ⟨i, hi⟩
    omega
  set a : L → ℝ := fun j => w (insert j (A.erase i)) with ha
  set b : L → ℝ := fun j => w (insert i (B.erase j)) with hb
  set p : L → L → ℝ := fun j l => w (insert j (insert l ((A.erase i).erase h))) with hp
  set q : L → L → ℝ := fun j l => w (insert i (insert h ((B.erase j).erase l))) with hq
  have pa : ∀ j ∈ B, 0 < a j := fun j hj => pos _ (cardA i hi j hj)
  have pb : ∀ j ∈ B, 0 < b j := fun j hj => pos _ (cardB j hj)
  have pA := pos A hA
  have pB := pos B hB
  have ne : B.Nonempty := by
    rw [← Finset.card_pos, hB, ← hA]
    exact Finset.card_pos.2 ⟨i, hi⟩
  -- The exchange of `h` after an element `j` has been exchanged.
  have h1 : ∀ j ∈ B, a j * w B ≤ 2 ^ (k - 3) * ∑ l ∈ B.erase j, p j l * b l := by
    intro j hj
    have d1 := insert_erase_sdiff (i := i) dis hj
    have d2 := sdiff_insert_erase (i := i) (j := j) dis
    have e := hw.exchange pos (k - 1) (i := h) (cardA i hi j hj) hB
      (by rw [d1, Finset.card_erase_of_mem hi, hA])
      (by rw [d1]; exact Finset.mem_erase.2 ⟨hih.symm, hh⟩)
    rw [d2, show k - 1 - 2 = k - 3 by omega] at e
    refine e.trans_eq (congrArg _ (Finset.sum_congr rfl fun l hl => ?_))
    have hjh : j ≠ h := fun e => dis j hj (e ▸ hh)
    have hlB := Finset.mem_of_mem_erase hl
    have s1 := sym (insert i (B.erase l)) (by simp) (by simp [hih.symm, hhB])
    rw [Finset.erase_insert (by simp [hiB])] at s1
    rw [s1, Finset.erase_insert_of_ne hjh, Finset.insert_comm]
  have h2 : ∀ j ∈ B, b j * w A ≤ 2 ^ (k - 3) * ∑ l ∈ B.erase j, q j l * a l := by
    intro j hj
    have dis' : ∀ z ∈ A, z ∉ B := fun z h1 h2 => dis z h2 h1
    have d1 := sdiff_insert_erase (i := j) (j := i) dis'
    have d2 := insert_erase_sdiff (i := j) dis' hi
    have e := hw.exchange pos (k - 1) (i := h) hA (cardB j hj)
      (by rw [d1, Finset.card_erase_of_mem hi, hA])
      (by rw [d1]; exact Finset.mem_erase.2 ⟨hih.symm, hh⟩)
    rw [d2, show k - 1 - 2 = k - 3 by omega, mul_comm (w A)] at e
    refine e.trans_eq (congrArg _ (Finset.sum_congr rfl fun l hl => ?_))
    have hlB := Finset.mem_of_mem_erase hl
    have hil : i ≠ l := fun e => hiB (e ▸ hlB)
    have hlh : l ≠ h := fun e => hhB (e ▸ hlB)
    have s1 := sym (insert l (A.erase h)) (by simp [hi, hih]) (by simp [hlh.symm])
    rw [Finset.erase_insert_of_ne hil.symm, Finset.insert_comm, Finset.erase_right_comm,
      Finset.insert_erase (Finset.mem_erase.2 ⟨hih.symm, hh⟩)] at s1
    rw [← s1, Finset.erase_insert_of_ne hil, mul_comm, Finset.insert_comm h i]
  have t1 : ∀ j ∈ B, ∀ l ∈ B, ∀ r ∈ B, j ≠ l → j ≠ r → l ≠ r →
      p j l * a r ≤ p j r * a l + p l r * a j := by
    intro j hj l hl r hr jl jr lr
    have hjA := dis j hj
    have hlA := dis l hl
    have hrA := dis r hr
    have hjh : j ≠ h := fun e => hjA (e ▸ hh)
    have hlh : l ≠ h := fun e => hlA (e ▸ hh)
    have hrh : r ≠ h := fun e => hrA (e ▸ hh)
    have t := hw ((A.erase i).erase h) j l h r (by simp [hjA]) (by simp [hlA]) (by simp)
      (by simp [hrA]) jl hjh jr hlh lr hrh.symm
    have e : ∀ z, insert h (insert z ((A.erase i).erase h)) = insert z (A.erase i) := fun z => by
      rw [Finset.insert_comm, Finset.insert_erase (Finset.mem_erase.2 ⟨hih.symm, hh⟩)]
    rw [e, Finset.insert_comm j h, Finset.insert_comm l h, e, e] at t
    linarith
  have t2 : ∀ j ∈ B, ∀ l ∈ B, ∀ r ∈ B, j ≠ l → j ≠ r → l ≠ r →
      q j r * b l ≤ q j l * b r + q l r * b j := by
    intro j hj l hl r hr jl jr lr
    have hij : i ≠ j := fun e => hiB (e ▸ hj)
    have hil : i ≠ l := fun e => hiB (e ▸ hl)
    have hir : i ≠ r := fun e => hiB (e ▸ hr)
    have hhj : h ≠ j := fun e => hhB (e ▸ hj)
    have hhl : h ≠ l := fun e => hhB (e ▸ hl)
    have hhr : h ≠ r := fun e => hhB (e ▸ hr)
    have t := hw (insert i (((B.erase j).erase l).erase r)) l h j r (by simp [hil.symm])
      (by simp [hih.symm, hhB]) (by simp [hij.symm]) (by simp [hir.symm])
      hhl.symm jl.symm lr hhj hhr jr
    set X := insert i (((B.erase j).erase l).erase r) with hX
    have el : insert l X = insert i ((B.erase j).erase r) := insert_erase_three hl jl lr
    have ej : insert j X = insert i ((B.erase l).erase r) := by
      rw [hX, Finset.erase_right_comm (a := j)]
      exact insert_erase_three hj jl.symm jr
    have er : insert r X = insert i ((B.erase j).erase l) := by
      rw [hX, Finset.erase_right_comm (a := l)]
      exact insert_erase_three hr jr lr.symm
    have e2 : insert j (insert r X) = insert i (B.erase l) := by
      rw [er, Finset.insert_comm, Finset.erase_right_comm,
        Finset.insert_erase (Finset.mem_erase.2 ⟨jl, hj⟩)]
    have e3 : insert l (insert j X) = insert i (B.erase r) := by
      rw [ej, Finset.insert_comm, Finset.erase_right_comm,
        Finset.insert_erase (Finset.mem_erase.2 ⟨lr, hl⟩)]
    have e5 : insert l (insert r X) = insert i (B.erase j) := by
      rw [er, Finset.insert_comm, Finset.insert_erase (Finset.mem_erase.2 ⟨jl.symm, hl⟩)]
    rw [Finset.insert_comm l h, el, e2, e3, e5, er, ej, Finset.insert_comm h i,
      Finset.insert_comm h i, Finset.insert_comm h i] at t
    linarith
  have np : ∀ j ∈ B, ∀ l ∈ B, j ≠ l → 0 ≤ p j l / (a j * a l) := fun j hj l hl jl =>
    div_nonneg (pos _ (cardP j hj l hl jl)).le (mul_pos (pa j hj) (pa l hl)).le
  have nq : ∀ j ∈ B, ∀ l ∈ B, j ≠ l → 0 ≤ q j l / (b j * b l) := fun j hj l hl jl =>
    div_nonneg (pos _ (cardQ j hj l hl jl)).le (mul_pos (pb j hj) (pb l hl)).le
  clear_value a b p q
  obtain ⟨j, hj, l, hl, jl, fin⟩ := exists_pair (C := fun j => a j * b j)
    (D := fun j l => p j l / (a j * a l)) (E := fun j l => q j l / (b j * b l))
    (κ := 2 ^ (k - 3)) ne pA pB (by positivity) (fun j hj => (mul_pos (pa j hj) (pb j hj)).le)
    np nq
    (fun j hj => by
      have aj := pa j hj
      refine le_of_mul_le_mul_left ((h1 j hj).trans_eq ?_) aj
      rw [mul_left_comm, Finset.mul_sum (a := a j)]
      refine congrArg _ (Finset.sum_congr rfl fun l hl => ?_)
      have al := pa l (Finset.mem_of_mem_erase hl)
      field_simp)
    (fun j hj => by
      have bj := pb j hj
      refine le_of_mul_le_mul_left ((h2 j hj).trans_eq ?_) bj
      rw [mul_left_comm, Finset.mul_sum (a := b j)]
      refine congrArg _ (Finset.sum_congr rfl fun l hl => ?_)
      have bl := pb l (Finset.mem_of_mem_erase hl)
      field_simp)
    (fun j hj l hl r hr jl jr lr => by
      have aj := pa j hj
      have al := pa l hl
      have ar := pa r hr
      have t := t1 j hj l hl r hr jl jr lr
      rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      have := mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ a j * a l * a r)
      linarith)
    (fun j hj l hl r hr jl jr lr => by
      have bj := pb j hj
      have bl := pb l hl
      have br := pb r hr
      have t := t2 j hj l hl r hr jl jr lr
      rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      have := mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ b j * b l * b r)
      linarith)
  have aj := pa j hj
  have al := pa l hl
  have bj := pb j hj
  have bl := pb l hl
  refine ⟨j, hj, l, hl, jl, fin.trans_eq ?_⟩
  rw [hB, hp, hq]
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Swap
end
