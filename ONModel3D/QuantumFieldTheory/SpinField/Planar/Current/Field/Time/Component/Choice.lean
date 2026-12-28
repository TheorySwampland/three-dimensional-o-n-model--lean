module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Component.Label

/-! A scalar functional may include an arbitrary positive prefix
of already chosen strands. Divide by the factorial of the remaining
number of choices so that a single admissible continuation suffices
at every step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Component

open StatisticalMechanics.Susceptibility.Average Trail
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] (R : Rotor V E)

def size (X Y p n : List V) : ℕ := 2 * (X.length + Y.length) + p.length + n.length

def price (k : ℕ) : ℝ := (k+1).factorial

theorem one_le_price (k : ℕ) : 1 ≤ price k := by
  unfold price
  exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (k+1))

theorem price_pos (k : ℕ) : 0 < price k := zero_lt_one.trans_le (one_le_price k)

private theorem pay {a b : ℝ} {m k l : ℕ} (hb : 0 ≤ b)
    (hab : a ≤ ((m : ℝ)+1) * b) (hm : m ≤ k) (hl : l < k) :
    a / price k ≤ b / price l := by
  have hp : ((m:ℝ)+1) * price l ≤ price k := by
    unfold price
    rw [Nat.factorial_succ k,Nat.cast_mul]
    exact mul_le_mul (by exact_mod_cast Nat.succ_le_succ hm)
      (by exact_mod_cast Nat.factorial_le hl) (by positivity) (by positivity)
  rw [div_le_div_iff₀ (price_pos k) (price_pos l)]
  exact (mul_le_mul_of_nonneg_right hab (price_pos l).le).trans
    ((show ((m:ℝ)+1) * b * price l = b * (((m:ℝ)+1) * price l) by ring).le.trans
      (mul_le_mul_of_nonneg_left hp hb))

omit [DecidableEq V] [Fintype E] in
private theorem select_term (d : V → ℕ) (f : V → ℝ) (g a : ℝ) (m : ℕ)
    (ht : ∑ y, (d y:ℝ) = m) (ha : a = (∑ y, (d y:ℝ) * f y) + g) :
    a ≤ ((m:ℝ)+1) * g ∨ ∃ y, 0 < d y ∧ a ≤ ((m:ℝ)+1) * f y := by
  have hm : 0 < (m:ℝ)+1 := by positivity
  by_contra! h
  let b := a / ((m:ℝ)+1)
  have hg : g < b := (lt_div_iff₀' hm).mpr h.1
  have hf : ∑ y, (d y:ℝ) * f y ≤ (m:ℝ) * b := by
    rw [← ht,Finset.sum_mul]
    refine Finset.sum_le_sum fun y _ => ?_
    rcases (d y).eq_zero_or_pos with h₀|h₁
    · simp [h₀]
    exact mul_le_mul_of_nonneg_left ((lt_div_iff₀' hm).mpr (h.2 y h₁)).le
      (Nat.cast_nonneg _)
  have he : ((m:ℝ)+1) * b = a := mul_div_cancel₀ _ hm.ne'
  rw [add_mul,one_mul] at he
  exact (ne_of_lt (add_lt_add_of_le_of_lt hf hg)) (ha.symm.trans he.symm)

abbrev Lens (V : Type) := Weight V →ₗ[ℝ] ℝ

def fee (X Y p n : List V) (L : Lens V) : ℝ := L (row R X Y p n) / price (size X Y p n)

theorem fee_comm (X Y p n : List V) (L : Lens V) : fee R X Y p n L = fee R Y X n p L := by
  have h : size X Y p n = size Y X n p := by unfold size; omega
  rw [fee,h,row_comm,fee]

theorem fee_double (x : V) (X Y p n : List V) (L : Lens V) :
    fee R (x :: X) Y p n L = fee R X Y (x :: x :: p) n L := by
  have h : size (x :: X) Y p n = size X Y (x :: x :: p) n := by
    simp only [size,List.length_cons]
    omega
  rw [fee,h,row_double,fee]

theorem fee_perm {X X' Y Y' p p' n n' : List V} (hx : X.Perm X') (hy : Y.Perm Y')
    (hp : p.Perm p') (hn : n.Perm n') (L : Lens V) :
    fee R X Y p n L = fee R X' Y' p' n' L := by
  simp only [fee,row_perm R hx hy hp hn,size,hx.length_eq,hy.length_eq,hp.length_eq,hn.length_eq]

theorem choose (X Y p n : List V) (x : V) (L : Lens V) (hL : Monotone L) :
    fee R X Y (x :: p) n L ≤ fee R X Y p n (L.comp (endAt R x)) ∨
    (∃ y n', n.Perm (y :: n') ∧
      fee R X Y (x :: p) n L ≤ fee R X Y p n' (L.comp (line R.base x y))) ∨
    (∃ y Y', Y.Perm (y :: Y') ∧
      fee R X Y (x :: p) n L ≤ fee R X Y' p (y :: n) (L.comp (line R.base x y))) := by
  let f (y : V) := L (line R.base x y (rest R X Y p n y))
  let g := L (endAt R x (row R X Y p n))
  have he : L (row R X Y (x :: p) n) = (∑ y, (count some Y n (some y) : ℝ) * f y) + g := by
    simp only [extract_row,map_add,map_sum,map_smul,smul_eq_mul,f,g]
  have hm : 2 * Y.length + n.length ≤ size X Y (x :: p) n := by
    simp only [size,List.length_cons]
    omega
  have hn {F : Weight V} (h : 0 ≤ F) : 0 ≤ L F := (map_zero L).ge.trans (hL h)
  rcases select_term (fun y => count some Y n (some y)) f g _ _ (count_total Y n) he
    with h|⟨y,hy,h⟩
  · left
    exact pay (hn (endAt_nonneg R x (row_nonneg R X Y p n))) h hm
      (by simp only [size,List.length_cons]; omega)
  right
  unfold f at h
  rcases counted hy with hY|hN
  · right
    have hs := List.perm_cons_erase hY
    have ht : Y.length = (Y.erase y).length + 1 := hs.length_eq
    rw [rest_eq R X p (.inl ⟨hs,rfl⟩)] at h
    exact ⟨y,_,hs,pay (hn (line_nonneg _ (row_nonneg R X _ p _) x y)) h hm
      (by simp only [size,List.length_cons]; omega)⟩
  · left
    have hs := List.perm_cons_erase hN
    have ht : n.length = (n.erase y).length + 1 := hs.length_eq
    rw [rest_eq R X p (.inr ⟨rfl,hs⟩)] at h
    exact ⟨y,_,hs,pay (hn (line_nonneg _ (row_nonneg R X Y p _) x y)) h hm
      (by simp only [size,List.length_cons]; omega)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Component
end
