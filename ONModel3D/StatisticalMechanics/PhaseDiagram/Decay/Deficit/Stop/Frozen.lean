module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Rise
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators

/-! The space of the frozen tables, positive/companion.md, the section on stopping, and the
bound of the rising rows of the noise by the frozen tables, positive/controller.md. A cell is a
table of an order at most `J` together with an endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Endpoint

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {K m J : ℕ} {site : Fin K → V}

/-- A table of an order at most `J` and an endpoint. -/
abbrev Cell (J K : ℕ) (V : Type) : Type := Σ r : Fin (J+1), (Fin r → V) × Fin (K+1)

/-- The first slot lies in the label, which excludes the empty table. Without a label there is
no restriction. -/
def Marked (I : Option (Set V)) {r : ℕ} (x : Fin r → V) : Prop :=
  I.elim True fun I => ∃ h : 0 < r, x ⟨0,h⟩ ∈ I

/-- The weight of a cell in the norm of the frozen tables. -/
def coef (site : Fin K → V) (m : ℕ) (A : ℝ) (L T : ℕ) (H : V → ℕ) (v : ℝ) (a : Cell J K V) : ℝ :=
  Real.sqrt (square A L T H v a.2.1 * mass site m a.2.1 a.2.2)

omit [Fintype V] [DecidableEq V] in
theorem square_nonneg {A : ℝ} {L T : ℕ} {H : V → ℕ} {v : ℝ} (hv : 0 < v) {r : ℕ} (x : Fin r → V) :
    0 ≤ square A L T H v x := div_nonneg Shape.weight_pos.le (by positivity)

omit [Fintype V] in
theorem coef_sq {A : ℝ} {L T : ℕ} {H : V → ℕ} {v : ℝ} (hv : 0 < v) (a : Cell J K V) :
    coef site m A L T H v a ^ 2 = square A L T H v a.2.1 * mass site m a.2.1 a.2.2 :=
  Real.sq_sqrt (mul_nonneg (square_nonneg hv _) (mass_nonneg _ _))

omit [Fintype V] in
/-- The mass of the endpoints after a step is at most the survival at the step. -/
theorem sum_mass_after {r : ℕ} (x : Fin r → V) (k : Fin K) :
    ∑ e : Fin (K+1), (if k.val < e.val then mass site m x e else 0) ≤ alive site m x k := by
  have h : ∑ e : Fin (K+1), (if k.val < e.val then mass site m x e else 0) =
      ∑ e ∈ Ico (k.val+1) (K+1), mass site m x e := by
    rw [Fin.sum_univ_eq_sum_range (fun e => if k.val < e then mass site m x e else 0) (K+1),
      ← sum_filter]
    refine sum_congr (Finset.ext fun e => ?_) fun _ _ => rfl
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  rw [h,sum_mass x (by omega)]
  exact alive_anti x k.val.le_succ

open scoped Classical in
/-- The rising rows of the noise. The kernel `ψ` is symmetric in the slots, the row of the
step `k` and the cell `a` reads the table with the observed site added. -/
def riseRow (site : Fin K → V) (m : ℕ) (A : ℝ) (L T : ℕ) (H : V → ℕ) (v : ℝ) (s : Fin K → ℝ)
    (I : Option (Set V)) (φ : ℕ → (r : ℕ) → (Fin r → V) → ℝ) (k : Fin K) (a : Cell J K V) : ℝ :=
  if k.val < a.2.2.val ∧ a.1.val + 1 ≤ J ∧ Marked I a.2.1 ∧ Rising A L T site H k a.2.1 then
    Real.sqrt (s k) * coef site m A L T H v a * φ k (a.1.val+1) (Fin.cons (site k) a.2.1) else 0

open scoped Classical in
/-- The frozen row with an endpoint before the last time. -/
def frozenRow (site : Fin K → V) (m : ℕ) (A : ℝ) (L T : ℕ) (H : V → ℕ) (v : ℝ)
    (I : Option (Set V)) (φ : ℕ → (r : ℕ) → (Fin r → V) → ℝ) (a : Cell J K V) : ℝ :=
  if Marked I a.2.1 then coef site m A L T H v a * φ a.2.2 a.1 a.2.1 else 0

/-- The square sum of the rising rows is at most `v ^ 2` times the square sum of the frozen rows. -/
theorem riseRow_le {A : ℝ} {L T : ℕ} (hL : 1 ≤ L) (H : V → ℕ) {v : ℝ} (hv : 0 < v)
    (hm : ∀ x, count site x K ≤ m) (hJ : J ≤ 2*m) {τ : ℝ} (hτ : 0 ≤ τ)
    {s : Fin K → ℝ} (hs : ∀ k, 0 ≤ s k ∧ s k ≤ τ/m) (I : Option (Set V))
    {φ : ℕ → (r : ℕ) → (Fin r → V) → ℝ}
    (hφ : ∀ k r (π : Equiv.Perm (Fin r)) y, φ k r (y ∘ π) = φ k r y) :
    ∑ k, ∑ a : Cell J K V, riseRow site m A L T H v s I φ k a ^ 2 ≤
      16 * Real.exp 1 * τ * v^2 * ∑ a : Cell J K V, frozenRow site m A L T H v I φ a ^ 2 := by
  classical
  let l (r : ℕ) (x : Fin r → V) : ℝ := if Marked I x then 1 else 0
  have hl0 (r) (x : Fin r → V) : 0 ≤ l r x := by
    simp only [l]
    split_ifs <;> norm_num
  let D : ℝ := 16 * Real.exp 1 * τ * v^2
  have hD : 0 ≤ D := by positivity
  let Z (r : ℕ) : ℝ := ∑ y : Fin r → V, ∑ e : Fin (K+1), l r y * (mass site m y e *
    (square A L T H v y * φ e r y ^ 2))
  have hZ (r : ℕ) : 0 ≤ Z r := sum_nonneg fun y _ => sum_nonneg fun e _ =>
    mul_nonneg (hl0 r y) (mul_nonneg (mass_nonneg y e) (mul_nonneg (square_nonneg hv y)
      (sq_nonneg _)))
  -- one order
  have h1 (r : ℕ) (hr : r + 1 ≤ J) : ∑ k, s k * ∑ x : Fin r → V, l r x * (alive site m x k *
      (if Rising A L T site H k x then
        square A L T H v x * φ k (r+1) (Fin.cons (site k) x) ^ 2 else 0)) ≤ D * Z (r+1) := by
    have h2 : ∑ y : Fin (r+1) → V, ∑ k : Fin K, l (r+1) y * (mass site m y k *
        (square A L T H v y * φ k (r+1) y ^ 2)) ≤ Z (r+1) := by
      refine sum_le_sum fun y _ => ?_
      rw [Fin.sum_univ_castSucc]
      exact le_add_of_nonneg_right (mul_nonneg (hl0 _ y) (mul_nonneg (mass_nonneg y _)
        (mul_nonneg (square_nonneg hv y) (sq_nonneg _))))
    cases I with
    | none =>
      refine (rise_le hL H hv hm (hr.trans hJ) hs univ (by simp)
        (φ := fun k => φ k (r+1)) (fun k => hφ k (r+1)) (l := l r) (l' := l (r+1)) (hl0 r)
        (hl0 (r+1)) fun a _ i x => by simp [l,Marked]).trans (mul_le_mul_of_nonneg_left h2 hD)
    | some I =>
      rcases Nat.eq_zero_or_pos r with rfl | hr0
      · have h3 (x : Fin 0 → V) : l 0 x = 0 := by simp [l,Marked]
        simp only [h3,zero_mul,sum_const_zero,mul_zero]
        exact mul_nonneg hD (hZ 1)
      · refine (rise_le hL H hv hm (hr.trans hJ) hs (univ.erase 0) (by
          rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
          omega) (φ := fun k => φ k (r+1)) (fun k => hφ k (r+1)) (l := l r) (l' := l (r+1)) (hl0 r)
          (hl0 (r+1)) fun a ha i x => ?_).trans (mul_le_mul_of_nonneg_left h2 hD)
        obtain ⟨b,rfl⟩ := Fin.exists_succ_eq.mpr (mem_erase.mp ha).1
        have h4 : (b.succ.insertNth i x : Fin (r+1) → V) 0 = x ⟨0,hr0⟩ := by
          have : (0 : Fin (r+1)) = b.succ.succAbove ⟨0,hr0⟩ := by
            rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def])]
            rfl
          rw [this,Fin.insertNth_apply_succAbove]
        have h5 : Marked (some I) (b.succ.insertNth i x : Fin (r+1) → V) ↔ Marked (some I) x := by
          simp only [Marked,Option.elim_some]
          constructor
          · rintro ⟨h,h'⟩
            exact ⟨hr0,h4 ▸ h'⟩
          · rintro ⟨h,h'⟩
            exact ⟨r.succ_pos,by rwa [show (⟨0,r.succ_pos⟩ : Fin (r+1)) = 0 from rfl,h4]⟩
        simp only [l,h5]
  -- the left side as a sum over the orders
  have h2 (k : Fin K) (a : Cell J K V) : riseRow site m A L T H v s I φ k a ^ 2 =
      if a.1.val + 1 ≤ J then s k * (l a.1 a.2.1 * ((if k.val < a.2.2.val then
        mass site m a.2.1 a.2.2 else 0) * (if Rising A L T site H k a.2.1 then
          square A L T H v a.2.1 * φ k (a.1.val+1) (Fin.cons (site k) a.2.1) ^ 2 else 0))) else 0 := by
    unfold riseRow
    by_cases h3 : a.1.val + 1 ≤ J
    · by_cases h4 : k.val < a.2.2.val
      · by_cases h5 : Marked I a.2.1
        · by_cases h6 : Rising A L T site H k a.2.1
          · rw [ite_eq_left ⟨h4,h3,h5,h6⟩,mul_pow,mul_pow,Real.sq_sqrt (hs k).1,coef_sq hv]
            simp only [l,h3,h4,h5,h6,ite_true]
            ring
          · simp [h6]
        · simp [l,h5]
      · simp [h4]
    · simp [h3]
  have h3 (k : Fin K) : ∑ a : Cell J K V, riseRow site m A L T H v s I φ k a ^ 2 ≤
      ∑ r : Fin (J+1), if r.val + 1 ≤ J then s k * ∑ x : Fin r → V, l r x * (alive site m x k *
        (if Rising A L T site H k x then
          square A L T H v x * φ k (r+1) (Fin.cons (site k) x) ^ 2 else 0)) else 0 := by
    rw [Fintype.sum_sigma]
    refine sum_le_sum fun r _ => ?_
    simp only [h2]
    by_cases hr : r.val + 1 ≤ J
    · simp only [hr,ite_true]
      rw [Fintype.sum_prod_type,mul_sum]
      refine sum_le_sum fun x _ => ?_
      have h8 (c : ℝ) (hc : 0 ≤ c) : ∑ e : Fin (K+1), (if k.val < e.val then
          mass site m x e else 0) * c ≤ alive site m x k * c := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (sum_mass_after x k) hc
      dsimp only
      rw [← mul_sum,← mul_sum]
      have h9 : 0 ≤ if Rising A L T site H k x then
          square A L T H v x * φ k (r.val+1) (Fin.cons (site k) x) ^ 2 else 0 := by
        split_ifs
        · exact mul_nonneg (square_nonneg hv x) (sq_nonneg _)
        · exact le_rfl
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (h8 _ h9) (hl0 r x)) (hs k).1
    · simp [hr]
  refine (sum_le_sum fun k _ => h3 k).trans ?_
  rw [sum_comm]
  have h4 : ∑ a : Cell J K V, frozenRow site m A L T H v I φ a ^ 2 = ∑ r : Fin (J+1), Z r := by
    rw [Fintype.sum_sigma]
    refine sum_congr rfl fun r _ => ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun y _ => sum_congr rfl fun e _ => ?_
    simp only [frozenRow,l]
    split_ifs
    · rw [mul_pow,coef_sq hv]
      ring
    · ring
  have h7 : ∑ r : Fin (J+1), Z r = Z 0 + ∑ r : Fin J, Z (r.val+1) := Fin.sum_univ_succ _
  rw [h4,h7,mul_add]
  refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg hD (hZ 0)))
  rw [Fin.sum_univ_castSucc,mul_sum]
  have h5 : (∑ k : Fin K, if (Fin.last J).val + 1 ≤ J then s k * ∑ x : Fin (Fin.last J) → V,
      l (Fin.last J) x * (alive site m x k * (if Rising A L T site H k x then
        square A L T H v x * φ k ((Fin.last J).val+1) (Fin.cons (site k) x) ^ 2 else 0)) else 0) = 0 := by
    refine sum_eq_zero fun k _ => ?_
    rw [ite_eq_right (by simp)]
  rw [h5,add_zero]
  refine sum_le_sum fun r _ => ?_
  have h6 : (r.castSucc : Fin (J+1)).val + 1 ≤ J := r.isLt
  simp only [h6,ite_true]
  exact h1 r.val r.isLt

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Endpoint
end
