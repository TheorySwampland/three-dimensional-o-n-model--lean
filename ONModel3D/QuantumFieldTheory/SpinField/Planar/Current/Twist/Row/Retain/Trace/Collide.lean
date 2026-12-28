module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Trace.Moment

/-! Tuples of graph vertices whose positions fail separation.
The enlarged cost uses just one largest terminal cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm

open MeasureTheory NonGaussian Bridge Bridge.Chain Bridge.Chain.Adaptive Relative
open Dipole.Label (Far)
open Relative.Weak (Spaced)
open Long.Cone.Calm (not_spaced sum_one_coord sum_pair_coord)
open scoped ENNReal Classical

variable {S : Arrival}

theorem collide {q s : S.I → ℝ} (hsq : s ≤ q) (hq : q ≤ 1) {o : Site} {i n : ℕ} {D ℓ : ℕ}
    (hℓ : 0 < ℓ) (hD : 1 ≤ D) (hR : D*ℓ + 2*ℓ ≤ 2^i) {P : Finset S.I}
    (hP : ∀ y ∈ P, (S.loc y) ∈ block o (i+n)) (b : S.I) (k : ℕ) :
    ∑ t ∈ (Fintype.piFinset fun _ : Fin (k+1) => P).filter
        (fun t => ¬ Spaced (List.ofFn fun j => (S.loc (t j))) (S.loc b) (D*ℓ) ℓ),
        ∏ j, ENNReal.ofReal (q (t j) - s (t j)) ≤
      (((k:ℝ≥0∞)+1)^2 + ((k:ℝ≥0∞)+1)) * (27 * cellMax S o i n s) *
        (∑ x ∈ P, ENNReal.ofReal (q x - s x))^k := by
  have hs1 : s ≤ 1 := hsq.trans hq
  set a : S.I → ℝ≥0∞ := fun y => if y ∈ P then ENNReal.ofReal (q y - s y) else 0
  have ha (y : S.I) : a y ≤ ENNReal.ofReal (1 - s y) := by
    simp only [a]
    split_ifs
    · exact ENNReal.ofReal_le_ofReal (by have h1 : q y ≤ 1 := hq y; linarith)
    · exact zero_le
  have hT : ∑ x, a x = ∑ x ∈ P, ENNReal.ofReal (q x - s x) := by
    rw [← Finset.sum_filter]; congr 1; ext; simp
  set M := 27 * cellMax S o i n s
  have hclose (R : ℕ) (hR' : R ≤ 2^i) (x : Site) :
      (∑ y, if ¬ Far R x (S.loc y) then a y else 0) ≤ M := by
    rw [← Finset.sum_filter]
    have h₁ : ∑ y ∈ Finset.univ.filter (fun y : S.I => ¬ Far R x (S.loc y)), a y ≤
        ∑ y ∈ P.filter (fun y => ¬ Far R x (S.loc y)), ENNReal.ofReal (1 - s y) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter _) (fun y => y ∈ P)]
      have h₂ : ∑ y ∈ (Finset.univ.filter (fun y : S.I => ¬ Far R x (S.loc y))).filter
          (fun y => y ∉ P), a y = 0 :=
        Finset.sum_eq_zero fun y hy => by simp [a,(Finset.mem_filter.mp hy).2]
      rw [h₂,add_zero]
      refine (Finset.sum_le_sum fun y _ => ha y).trans_eq ?_
      congr 1; ext y; simp [and_comm]
    exact h₁.trans (close_le hs1 hR' hP x)
  have hF (t : Fin (k+1) → S.I) : (∏ l, a (t l)) = if t ∈ Fintype.piFinset (fun _ => P) then
      ∏ j, ENNReal.ofReal (q (t j) - s (t j)) else 0 := by
    split_ifs with ht
    · exact Finset.prod_congr rfl fun j _ => by simp [a,Fintype.mem_piFinset.mp ht j]
    · rw [Fintype.mem_piFinset] at ht
      push Not at ht
      obtain ⟨j,hj⟩ := ht
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [a,hj])
  have hL : ∑ t ∈ (Fintype.piFinset fun _ : Fin (k+1) => P).filter
      (fun t => ¬ Spaced (List.ofFn fun j => (S.loc (t j))) (S.loc b) (D*ℓ) ℓ),
        ∏ j, ENNReal.ofReal (q (t j) - s (t j)) =
      ∑ t : Fin (k+1) → S.I, if ¬ Spaced (List.ofFn fun j => (S.loc (t j))) (S.loc b) (D*ℓ) ℓ then
        ∏ l, a (t l) else 0 := by
    rw [Finset.sum_filter]
    symm
    rw [← Finset.sum_subset (Finset.subset_univ (Fintype.piFinset fun _ : Fin (k+1) => P))]
    · refine Finset.sum_congr rfl fun t ht => ?_
      rw [hF t]
      simp [ht]
    · intro t _ ht
      rw [hF t]
      simp [ht]
  rw [hL]
  have hpt (t : Fin (k+1) → S.I) :
      (if ¬ Spaced (List.ofFn fun j => (S.loc (t j))) (S.loc b) (D*ℓ) ℓ then ∏ l, a (t l) else 0) ≤
        ∑ p, ∑ p' ∈ Finset.univ.erase p,
          (if ¬ Far (D*ℓ+2*ℓ) (S.loc (t p')) (S.loc (t p)) then ∏ l, a (t l) else 0) +
        ∑ p, (if ¬ Far (2*ℓ) (S.loc b) (S.loc (t p)) then ∏ l, a (t l) else 0) := by
    split_ifs with hn
    · exact zero_le
    · rcases not_spaced hℓ (by nlinarith) hn with ⟨j,j',hj,hf⟩ | ⟨j,hf⟩
      · refine le_add_right ?_
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j'))
        refine le_trans ?_ (Finset.single_le_sum (f := fun p' =>
          if ¬ Far (D*ℓ+2*ℓ) (S.loc (t p')) (S.loc (t j')) then ∏ l, a (t l) else 0)
          (fun _ _ => zero_le) (Finset.mem_erase.mpr ⟨hj.ne,Finset.mem_univ j⟩))
        simp [hf]
      · refine le_add_left ?_
        refine le_trans ?_ (Finset.single_le_sum (f := fun p =>
          if ¬ Far (2*ℓ) (S.loc b) (S.loc (t p)) then ∏ l, a (t l) else 0) (fun _ _ => zero_le)
          (Finset.mem_univ j))
        simp [hf]
  refine (Finset.sum_le_sum fun t _ => hpt t).trans ?_
  rw [Finset.sum_add_distrib]
  have h₁ : ∑ t : Fin (k+1) → S.I, ∑ p, ∑ p' ∈ Finset.univ.erase p,
      (if ¬ Far (D*ℓ+2*ℓ) (S.loc (t p')) (S.loc (t p)) then ∏ l, a (t l) else 0) ≤
      ((k:ℝ≥0∞)+1)^2 * (M * (∑ x, a x)^k) := by
    rw [Finset.sum_comm]
    have hp (p : Fin (k+1)) : ∑ t : Fin (k+1) → S.I, ∑ p' ∈ Finset.univ.erase p,
        (if ¬ Far (D*ℓ+2*ℓ) (S.loc (t p')) (S.loc (t p)) then ∏ l, a (t l) else 0) ≤
        ((k:ℝ≥0∞)+1) * (M * (∑ x, a x)^k) := by
      rw [Finset.sum_comm]
      refine (Finset.sum_le_sum fun p' hp' => sum_pair_coord a
        (fun x y => ¬ Far (D*ℓ+2*ℓ) (S.loc x) (S.loc y)) (Finset.mem_erase.mp hp').1
        fun x => hclose _ hR (S.loc x)).trans ?_
      rw [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul,Nat.add_sub_cancel]
      exact mul_le_mul' (le_add_right le_rfl) le_rfl
    refine (Finset.sum_le_sum fun p _ => hp p).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
    push_cast
    rw [sq]
  have h₂ : ∑ t : Fin (k+1) → S.I, ∑ p, (if ¬ Far (2*ℓ) (S.loc b) (S.loc (t p)) then ∏ l, a (t l) else 0) ≤
      ((k:ℝ≥0∞)+1) * (M * (∑ x, a x)^k) := by
    rw [Finset.sum_comm]
    have hp (p : Fin (k+1)) : ∑ t : Fin (k+1) → S.I,
        (if ¬ Far (2*ℓ) (S.loc b) (S.loc (t p)) then ∏ l, a (t l) else 0) ≤ M * (∑ x, a x)^k := by
      rw [sum_one_coord a (fun y => ¬ Far (2*ℓ) (S.loc b) (S.loc y)) p]
      exact mul_le_mul' (hclose (2*ℓ) (le_trans (by omega) hR) (S.loc b)) le_rfl
    refine (Finset.sum_le_sum fun p _ => hp p).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    rfl
  refine (add_le_add h₁ h₂).trans_eq ?_
  rw [hT]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm
end
