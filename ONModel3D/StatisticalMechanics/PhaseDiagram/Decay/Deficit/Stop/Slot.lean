module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Endpoint
public import Mathlib.Data.Fintype.BigOperators

/-! The endpoint of a table as the minimum of independent endpoints of its slots,
positive/insert.md, the section on the endpoints. The empty table ends at the last time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Endpoint

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {K m r : ℕ} {site : Fin K → V}

/-- The mass of an endpoint of a single slot. -/
def own (site : Fin K → V) (m : ℕ) (x : V) (e : ℕ) : ℝ :=
  if e < K then life site m x e - life site m x (e+1) else life site m x e

/-- The earliest endpoint. -/
def first (e : Fin r → Fin (K+1)) : ℕ := univ.inf (α := WithTop ℕ) (fun a => ((e a).val : WithTop ℕ))
  |>.untopD K

omit [Fintype V] in
theorem own_nonneg (x : V) (e : ℕ) : 0 ≤ own site m x e := by
  unfold own
  split_ifs
  · exact sub_nonneg.mpr (life_anti x e.le_succ)
  · exact life_nonneg x e

omit [Fintype V] in
theorem sum_own (x : V) {k : ℕ} (hk : k ≤ K) :
    ∑ e : Fin (K+1), (if k ≤ e.val then own site m x e else 0) = life site m x k := by
  have h := sum_mass (site := site) (m := m) (fun _ : Fin 1 => x) hk
  have h₁ (e : ℕ) : mass site m (fun _ : Fin 1 => x) e = own site m x e := by
    simp [mass,own,alive]
  have h₂ : alive site m (fun _ : Fin 1 => x) k = life site m x k := by simp [alive]
  simp only [h₁] at h
  rw [h₂] at h
  rw [← h,Fin.sum_univ_eq_sum_range (fun e => if k ≤ e then own site m x e else 0) (K+1),
    ← sum_filter]
  refine sum_congr (Finset.ext fun e => ?_) fun _ _ => rfl
  simp only [mem_filter,mem_range,mem_Ico]
  omega

theorem le_first {e : Fin r → Fin (K+1)} {k : ℕ} (hk : k ≤ K) :
    k ≤ first e ↔ ∀ a, k ≤ (e a).val := by
  rw [first]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simpa using hk
  · have h : univ.inf (α := WithTop ℕ) (fun a : Fin r => ((e a).val : WithTop ℕ)) ≠ ⊤ := by
      intro h
      have := (inf_le (mem_univ (⟨0,hr⟩ : Fin r)) :
        univ.inf (α := WithTop ℕ) (fun a => ((e a).val : WithTop ℕ)) ≤ _)
      rw [h,top_le_iff] at this
      exact WithTop.coe_ne_top this
    obtain ⟨n,hn⟩ := WithTop.ne_top_iff_exists.mp h
    rw [← hn,WithTop.untopD_coe,← WithTop.coe_le_coe,hn,Finset.le_inf_iff]
    simp

theorem first_le (e : Fin r → Fin (K+1)) : first e ≤ K := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [first]
  · by_contra! h
    have := (le_first (e := e) le_rfl).mp h.le ⟨0,hr⟩
    have h₁ : first e = K ∨ first e > K := by omega
    have h₂ : univ.inf (α := WithTop ℕ) (fun a => ((e a).val : WithTop ℕ)) ≤ ((e ⟨0,hr⟩).val : WithTop ℕ) :=
      inf_le (mem_univ _)
    have h₃ : first e ≤ (e ⟨0,hr⟩).val := by
      rw [first]
      exact WithTop.untopD_le h₂
    have := (e ⟨0,hr⟩).isLt
    omega

omit [Fintype V] in
/-- The product law of the slot endpoints has the survival of the table. -/
theorem sum_first_ge (x : Fin r → V) {k : ℕ} (hk : k ≤ K) :
    ∑ e : Fin r → Fin (K+1), (if k ≤ first e then ∏ a, own site m (x a) (e a) else 0) =
      alive site m x k := by
  have h₁ (e : Fin r → Fin (K+1)) : (if k ≤ first e then ∏ a, own site m (x a) (e a) else 0) =
      ∏ a, if k ≤ (e a).val then own site m (x a) (e a) else 0 := by
    by_cases h : k ≤ first e
    · rw [ite_eq_left h]
      exact prod_congr rfl fun a _ => (ite_eq_left ((le_first hk).mp h a)).symm
    · rw [ite_eq_right h]
      have h₂ : ∃ a, ¬ k ≤ (e a).val := by
        by_contra! h₂
        exact h ((le_first hk).mpr h₂)
      obtain ⟨a,ha⟩ := h₂
      exact (prod_eq_zero (mem_univ a) (ite_eq_right ha)).symm
  simp only [h₁]
  rw [← Fintype.prod_sum fun (a : Fin r) (e : Fin (K+1)) =>
    if k ≤ e.val then own site m (x a) e else 0]
  exact prod_congr rfl fun a _ => sum_own (x a) hk

omit [Fintype V] in
/-- The earliest of independent slot endpoints has the masses of the table. -/
theorem min_mass (x : Fin r → V) (f : ℕ → ℝ) :
    ∑ e : Fin r → Fin (K+1), (∏ a, own site m (x a) (e a)) * f (first e) =
      ∑ e : Fin (K+1), mass site m x e * f e := by
  let g (k : ℕ) : ℝ := ∑ e : Fin r → Fin (K+1), if first e = k then ∏ a, own site m (x a) (e a) else 0
  have hg (k : ℕ) (hk : k ≤ K) : g k = mass site m x k := by
    have h₁ (e : Fin r → Fin (K+1)) : (if first e = k then ∏ a, own site m (x a) (e a) else 0) =
        (if k ≤ first e then ∏ a, own site m (x a) (e a) else 0) -
          if k+1 ≤ first e then ∏ a, own site m (x a) (e a) else 0 := by
      rcases lt_trichotomy (first e) k with h | h | h
      · rw [ite_eq_right h.ne,ite_eq_right (by omega),ite_eq_right (by omega),sub_zero]
      · rw [ite_eq_left h,ite_eq_left h.ge,ite_eq_right (by omega),sub_zero]
      · rw [ite_eq_right h.ne',ite_eq_left h.le,ite_eq_left (by omega),sub_self]
    simp only [g,h₁]
    rw [sum_sub_distrib,sum_first_ge x hk,mass]
    rcases hk.eq_or_lt with rfl | h
    · have h₂ : ∑ e : Fin r → Fin (k+1), (if k+1 ≤ first e then ∏ a, own site m (x a) (e a) else 0) = 0 :=
        sum_eq_zero fun e _ => ite_eq_right (by have := first_le e; omega)
      rw [h₂,ite_eq_right (lt_irrefl k),sub_zero]
    · rw [ite_eq_left h,sum_first_ge x h]
  have h₁ (e : Fin r → Fin (K+1)) : (∏ a, own site m (x a) (e a)) * f (first e) =
      ∑ k : Fin (K+1), if first e = k.val then (∏ a, own site m (x a) (e a)) * f k else 0 := by
    rw [sum_eq_single_of_mem (⟨first e,Nat.lt_succ_of_le (first_le e)⟩ : Fin (K+1)) (mem_univ _)
      fun k _ hk => ite_eq_right fun h => hk (Fin.ext h.symm),ite_eq_left rfl]
  simp only [h₁]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [← hg k (Nat.lt_succ_iff.mp k.isLt),sum_mul]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Endpoint
end
