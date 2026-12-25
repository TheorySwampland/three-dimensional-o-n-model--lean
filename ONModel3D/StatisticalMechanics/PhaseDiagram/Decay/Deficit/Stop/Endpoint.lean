module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Base.Shape
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! The endpoints of the tables, positive/phase.md (1). A site is read `m` times, its survival
falls by one half in equal parts and then to zero with the last reading. The survival of a
table is the product over its slots, the mass of an endpoint is the loss of survival at this
time. The square sum of the next order over the observed site is shared by all slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Endpoint

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {K m r : ℕ} {site : Fin K → V}

/-- The number of readings of a site before the step `k`. -/
def count (site : Fin K → V) (x : V) (k : ℕ) : ℕ := #{l : Fin K | l.val < k ∧ site l = x}

/-- The survival of a site. -/
def life (site : Fin K → V) (m : ℕ) (x : V) (k : ℕ) : ℝ :=
  if count site x k < m then 1 - count site x k / (2 * m) else 0

/-- The survival of a table. -/
def alive (site : Fin K → V) (m : ℕ) (x : Fin r → V) (k : ℕ) : ℝ := ∏ a, life site m (x a) k

/-- The mass of an endpoint of a table. -/
def mass (site : Fin K → V) (m : ℕ) (x : Fin r → V) (e : ℕ) : ℝ :=
  if e < K then alive site m x e - alive site m x (e+1) else alive site m x e

omit [Fintype V] in
theorem count_mono (x : V) : Monotone (count site x) := fun _ _ hk =>
  card_le_card fun _ hl => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hl).2.1.trans_le hk,
    (mem_filter.mp hl).2.2⟩

omit [Fintype V] in
theorem count_succ (k : Fin K) : count site (site k) (k.val+1) = count site (site k) k + 1 := by
  rw [count,count,← card_insert_of_notMem (a := k) (by simp)]
  congr 1
  ext l
  simp only [mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff]
  constructor
  · rintro ⟨h,h'⟩
    by_cases he : l.val = k.val
    · exact .inl he
    · exact .inr ⟨by omega,h'⟩
  · rintro (h | ⟨h,h'⟩)
    · exact ⟨by omega,congrArg site (Fin.ext h)⟩
    · exact ⟨by omega,h'⟩

omit [Fintype V] in
theorem life_nonneg (x : V) (k : ℕ) : 0 ≤ life site m x k := by
  unfold life
  split_ifs with h
  · have hm : (0:ℝ) < m := Nat.cast_pos.mpr (by omega)
    have h' : (count site x k : ℝ) ≤ m := Nat.cast_le.mpr h.le
    rw [sub_nonneg,div_le_one (by positivity)]
    linarith
  · exact le_rfl

omit [Fintype V] in
theorem life_le_one (x : V) (k : ℕ) : life site m x k ≤ 1 := by
  unfold life
  split_ifs
  · have : (0:ℝ) ≤ count site x k / (2 * m) := by positivity
    linarith
  · exact zero_le_one

omit [Fintype V] in
theorem half_le_life {x : V} {k : ℕ} (h : count site x k < m) : 1/2 ≤ life site m x k := by
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr (by omega)
  have h' : (count site x k : ℝ) ≤ m := Nat.cast_le.mpr h.le
  rw [life,ite_eq_left h]
  have : (count site x k : ℝ) / (2*m) ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

omit [Fintype V] in
theorem life_anti (x : V) : Antitone (life site m x) := fun k l hk => by
  by_cases h : count site x l < m
  · have h' := (count_mono (site := site) x hk).trans_lt h
    rw [life,life,ite_eq_left h,ite_eq_left h']
    have := Nat.cast_le (α := ℝ) |>.mpr (count_mono (site := site) x hk)
    gcongr
  · rw [life,ite_eq_right h]
    exact life_nonneg x k

omit [Fintype V] in
theorem alive_nonneg (x : Fin r → V) (k : ℕ) : 0 ≤ alive site m x k :=
  prod_nonneg fun a _ => life_nonneg (x a) k

omit [Fintype V] in
theorem alive_anti (x : Fin r → V) : Antitone (alive site m x) := fun _ _ hk =>
  prod_le_prod₀ (fun a _ => life_nonneg (x a) _) fun a _ => life_anti (x a) hk

omit [Fintype V] in
theorem mass_nonneg (x : Fin r → V) (e : ℕ) : 0 ≤ mass site m x e := by
  unfold mass
  split_ifs
  · exact sub_nonneg.mpr (alive_anti x e.le_succ)
  · exact alive_nonneg x e

omit [Fintype V] in
/-- The mass of the later endpoints is the survival. -/
theorem sum_mass (x : Fin r → V) {k : ℕ} (hk : k ≤ K) :
    ∑ e ∈ Ico k (K+1), mass site m x e = alive site m x k := by
  rw [sum_Ico_succ_top hk]
  have h : ∑ e ∈ Ico k K, mass site m x e = alive site m x k - alive site m x K := by
    have e₁ : ∀ e ∈ Ico k K, mass site m x e = alive site m x e - alive site m x (e+1) :=
      fun e he => ite_eq_left (mem_Ico.mp he).2
    rw [sum_congr rfl e₁,← neg_inj,← sum_neg_distrib]
    simp only [neg_sub]
    exact sum_Ico_sub _ hk
  rw [h,mass,ite_eq_right (lt_irrefl K)]
  ring

omit [Fintype V] in
/-- The survival of a site falls by a fixed part of `1 / m` with each of its readings. -/
theorem life_step (k : Fin K) (hm : count site (site k) k < m) :
    life site m (site k) (k.val+1) ≤ (1 - 1/(2*m)) * life site m (site k) k := by
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr (by omega)
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have h2 : (0:ℝ) ≤ 1 - 1/(2*m) := by
    rw [sub_nonneg,div_le_one (by positivity)]
    linarith
  by_cases h : count site (site k) (k.val+1) < m
  · rw [life,life,ite_eq_left h,ite_eq_left hm,count_succ]
    push_cast
    have : (0:ℝ) ≤ 1/(2*m) * (count site (site k) k / (2*m)) := by positivity
    have e : ((count site (site k) k : ℝ) + 1)/(2*m) = count site (site k) k/(2*m) + 1/(2*m) := by
      ring
    rw [e]
    linarith
  · rw [life,ite_eq_right h]
    exact mul_nonneg h2 (life_nonneg _ _)

theorem pow_le {t : ℝ} {n : ℕ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (hn : n * t ≤ 1) :
    (1-t)^n ≤ 1 - n*t/2 := by
  have h2 : (0:ℝ) ≤ n*t := by positivity
  have h3 := one_add_mul_le_pow (a := t) (by linarith) n
  have h4 : (1+t)^n * (1-t)^n ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have h5 : 0 ≤ (1-t)^n := pow_nonneg (by linarith) n
  have h6 := (mul_le_mul_of_nonneg_right h3 h5).trans h4
  nlinarith

omit [Fintype V] in
/-- The mass of an endpoint at a reading pays for all slots at the observed site. -/
theorem mass_ge (y : Fin r → V) (k : Fin K) (hm : count site (site k) k < m) (hr : r ≤ 2*m) :
    (#{a | y a = site k} : ℝ) / (4*m) * alive site m y k ≤ mass site m y k := by
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr (by omega)
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  let n := #{a | y a = site k}
  have hn : (n:ℝ) * (1/(2*m)) ≤ 1 := by
    rw [mul_one_div,div_le_one (by positivity)]
    exact_mod_cast ((card_filter_le _ _).trans (by simp)).trans hr
  have ht : (1:ℝ)/(2*m) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have h2 : alive site m y (k.val+1) ≤ (1 - 1/(2*m))^n * alive site m y k := by
    have h3 : (1 - 1/(2*(m:ℝ)))^n = ∏ a, if y a = site k then 1 - 1/(2*(m:ℝ)) else 1 := by
      rw [← prod_filter,prod_const]
    rw [alive,alive,h3,← prod_mul_distrib]
    refine prod_le_prod₀ (fun a _ => life_nonneg _ _) fun a _ => ?_
    by_cases h : y a = site k
    · rw [ite_eq_left h,h]
      exact life_step k hm
    · rw [ite_eq_right h,one_mul]
      exact life_anti _ k.val.le_succ
  have h4 := pow_le (by positivity : (0:ℝ) ≤ 1/(2*m)) ht hn
  rw [mass,ite_eq_left k.isLt]
  have h5 := mul_le_mul_of_nonneg_right h4 (alive_nonneg (site := site) (m := m) y k)
  have h6 : (n:ℝ)/(4*m) = n*(1/(2*m))/2 := by
    field_simp
    ring
  change (n:ℝ)/(4*m) * _ ≤ _
  rw [h6]
  linarith

/-- A sum over the tables with the observed site in one of the slots `A`. -/
theorem sum_insert (A : Finset (Fin (r+1))) (i : V) {f : (Fin (r+1) → V) → ℝ}
    (hf : ∀ (π : Equiv.Perm (Fin (r+1))) y, f (y ∘ π) = f y) {l : (Fin r → V) → ℝ}
    {l' : (Fin (r+1) → V) → ℝ} (hl : ∀ a ∈ A, ∀ x : Fin r → V, l' (a.insertNth i x) = l x) :
    #A * ∑ x : Fin r → V, l x * f (Fin.cons i x) =
      ∑ y, #{a ∈ A | y a = i} * (l' y * f y) := by
  have h1 (a : Fin (r+1)) (ha : a ∈ A) : ∑ x : Fin r → V, l x * f (Fin.cons i x) =
      ∑ y, if y a = i then l' y * f y else 0 := by
    rw [← (Fin.insertNthEquiv (fun _ => V) a).sum_comp,Fintype.sum_prod_type]
    simp only [Fin.insertNthEquiv_apply,Fin.insertNth_apply_same]
    rw [sum_eq_single_of_mem i (mem_univ i) fun j _ hj => by simp [hj]]
    refine sum_congr rfl fun x _ => ?_
    rw [ite_eq_left rfl,hl a ha,← Fin.cons_comp_cycleRange,hf]
  rw [← nsmul_eq_mul,← sum_const,sum_congr rfl h1,sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]

/-- The square sum of the next order over the observed site is shared by the slots `A`. -/
theorem share_le (hm : ∀ x, count site x K ≤ m) (hr : r+1 ≤ 2*m) {τ : ℝ}
    {s : Fin K → ℝ} (hs : ∀ k, 0 ≤ s k ∧ s k ≤ τ/m) (A : Finset (Fin (r+1)))
    {f : Fin K → (Fin (r+1) → V) → ℝ} (hf0 : ∀ k y, 0 ≤ f k y)
    (hf : ∀ k (π : Equiv.Perm (Fin (r+1))) y, f k (y ∘ π) = f k y) {l : (Fin r → V) → ℝ}
    {l' : (Fin (r+1) → V) → ℝ} (hl0 : ∀ x, 0 ≤ l x) (hl0' : ∀ y, 0 ≤ l' y)
    (hl : ∀ a ∈ A, ∀ i, ∀ x : Fin r → V, l' (a.insertNth i x) = l x) :
    #A * ∑ k, s k * ∑ x : Fin r → V, l x * (alive site m x k * f k (Fin.cons (site k) x)) ≤
      8 * τ * ∑ y, ∑ k : Fin K, l' y * (mass site m y k * f k y) := by
  have hc (k : Fin K) : count site (site k) k < m := by
    have h := (count_mono (site := site) (site k) (Nat.succ_le_of_lt k.isLt)).trans (hm (site k))
    rw [Nat.succ_eq_add_one,count_succ] at h
    omega
  rw [sum_comm,mul_sum,mul_sum]
  refine sum_le_sum fun k _ => ?_
  have hm0 : (0:ℝ) < m := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt (hc k))
  have h1 (x : Fin r → V) : alive site m x k ≤ 2 * alive site m (Fin.cons (site k) x) k := by
    have : alive site m (Fin.cons (site k) x : Fin (r+1) → V) k =
        life site m (site k) k * alive site m x k := by
      rw [alive,Fin.prod_univ_succ]
      rfl
    rw [this]
    have h2 := half_le_life (hc k)
    have h3 := alive_nonneg (site := site) (m := m) x k
    nlinarith
  have hsym (π : Equiv.Perm (Fin (r+1))) (y : Fin (r+1) → V) :
      alive site m (y ∘ π) k * f k (y ∘ π) = alive site m y k * f k y := by
    rw [hf]
    congr 1
    exact Equiv.prod_comp π fun a => life site m (y a) k
  have h4 := sum_insert A (site k) (f := fun y => alive site m y k * f k y) hsym (fun a ha => hl a ha (site k))
  have h5 : ∑ x : Fin r → V, l x * (alive site m x k * f k (Fin.cons (site k) x)) ≤
      2 * ∑ x : Fin r → V, l x * (alive site m (Fin.cons (site k) x) k *
        f k (Fin.cons (site k) x)) := by
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h1 x)
      (hf0 k (Fin.cons (site k) x))) (hl0 x)
    linarith
  have h6 : ∑ y, (#{a ∈ A | y a = site k} : ℝ) * (l' y * (alive site m y k * f k y)) ≤
      4*m * ∑ y, l' y * (mass site m y k * f k y) := by
    rw [mul_sum]
    refine sum_le_sum fun y _ => ?_
    have h7 := mass_ge (site := site) (m := m) y k (hc k) hr
    have h8 : (#{a ∈ A | y a = site k} : ℝ) ≤ #{a | y a = site k} :=
      Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (subset_univ A)))
    have h9 : (#{a | y a = site k} : ℝ) * alive site m y k ≤ 4*m * mass site m y k := by
      have := mul_le_mul_of_nonneg_left h7 (by positivity : (0:ℝ) ≤ 4*m)
      refine le_trans (le_of_eq ?_) this
      field_simp
    have h10 := mul_nonneg (hl0' y) (hf0 k y)
    have h11 := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right h8
      (alive_nonneg (site := site) (m := m) y k)).trans h9) h10
    linarith
  have h12 : 0 ≤ ∑ y, l' y * (mass site m y k * f k y) := sum_nonneg fun y _ =>
    mul_nonneg (hl0' y) (mul_nonneg (mass_nonneg y k) (hf0 k y))
  have h13 := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (α := ℝ) #A)
  have h14 : (#A:ℝ) * ∑ x : Fin r → V, l x * (alive site m x k * f k (Fin.cons (site k) x)) ≤
      2 * (4*m * ∑ y, l' y * (mass site m y k * f k y)) := by
    refine h13.trans ?_
    rw [mul_left_comm,h4]
    exact mul_le_mul_of_nonneg_left h6 zero_le_two
  have h15 := mul_le_mul_of_nonneg_left h14 (hs k).1
  have h16 := mul_le_mul_of_nonneg_right (hs k).2 (by positivity :
    0 ≤ 2 * (4*(m:ℝ) * ∑ y, l' y * (mass site m y k * f k y)))
  calc (#A:ℝ) * (s k * ∑ x : Fin r → V, l x * (alive site m x k * f k (Fin.cons (site k) x)))
      = s k * (#A * ∑ x : Fin r → V, l x * (alive site m x k * f k (Fin.cons (site k) x))) := by
        ring
    _ ≤ τ/m * (2 * (4*m * ∑ y, l' y * (mass site m y k * f k y))) := h15.trans h16
    _ = 8*τ * ∑ y, l' y * (mass site m y k * f k y) := by
        field_simp
        ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Endpoint
end
