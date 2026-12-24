module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Coordinate
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Weak.Spacing

/-! The tuples which are not separated. Two of their sites are close, or one site
is close to the terminal vertex, and the times near a site are at most 27 times
the largest time in a cell of the tiling. So these tuples cost one largest cell
time and the other coordinates freely. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm

open MeasureTheory
open Bridge Bridge.Chain Bridge.Chain.Adaptive Relative
open Bridge.Marked (stay)
open Bridge.Prediction (observedSites mem_observedSites)
open Dipole.Label (Far)
open Relative.Weak (Spaced)
open scoped ENNReal

/-- A tuple which is not separated has two close sites or a site close to the end. -/
theorem not_spaced {k : ℕ} {w : Fin k → Site} {b : Site} {d ℓ : ℕ} (hℓ : 0 < ℓ) (hd : ℓ ≤ d)
    (h : ¬ Spaced (List.ofFn w) b d ℓ) :
    (∃ j j', j < j' ∧ ¬ Far (d+2*ℓ) (w j) (w j')) ∨ ∃ j, ¬ Far (2*ℓ) b (w j) := by
  by_contra hn
  push Not at hn
  have hs : Spaced (List.ofFn w) b d ℓ :=
    ⟨hℓ,hd,List.pairwise_ofFn.mpr fun j j' hj => hn.1 j j' hj,fun x hx => by
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
      exact hn.2 j⟩
  exact h hs

theorem coord_close {x y : Site} {R : ℕ} (h : ¬ Far R x y) (k : Fin 3) : |y k - x k| ≤ R := by
  unfold Far at h
  push Not at h
  have h₁ : dist (y k) (x k) < R := (dist_le_pi_dist y x k).trans_lt (by rw [dist_comm]; exact h)
  rw [Int.dist_eq] at h₁
  have h₂ : ((|y k - x k| : ℤ) : ℝ) < R := by push_cast; exact h₁
  exact_mod_cast h₂.le

variable {Λ : Finset Site}

open scoped Classical

/-- The time at the sites of P close to x is at most 27 largest cells. -/
theorem close_le {s : ↥Λ → ℝ} (hs : s ≤ 1) {o : Site} {i n R : ℕ} (hR : R ≤ 2^i)
    {P : Finset ↥Λ} (hP : ∀ y ∈ P, y.val ∈ block o (i+n)) (x : Site) :
    ∑ y ∈ P.filter (fun y => ¬ Far R x y.val), ENNReal.ofReal (1 - s y) ≤
      27 * cellMax o i n s := by
  refine (near_sum (fun y => ENNReal.ofReal (1 - s y)) o i n x fun y hy => ⟨hP y
    (Finset.mem_filter.mp hy).1,fun k => (coord_close (Finset.mem_filter.mp hy).2 k).trans
      (by exact_mod_cast hR)⟩).trans ?_
  have he (g : Fin 3 → ℤ) : ∑ y ∈ observedSites Λ (tile o i g), ENNReal.ofReal (1 - s y) =
      ENNReal.ofReal (stay (observedSites Λ (tile o i g)) s) := by
    rw [stay,ENNReal.ofReal_sum_of_nonneg fun y _ => by have h1 : s y ≤ 1 := hs y; linarith]
  simp only [he]
  exact near_sup _

/-- The tuples of sites of P which are not separated, against one largest cell. -/
theorem collide {q s : ↥Λ → ℝ} (hsq : s ≤ q) (hq : q ≤ 1) {o : Site} {i n : ℕ} {D ℓ : ℕ}
    (hℓ : 0 < ℓ) (hD : 1 ≤ D) (hR : D*ℓ + 2*ℓ ≤ 2^i) {P : Finset ↥Λ}
    (hP : ∀ y ∈ P, y.val ∈ block o (i+n)) (b : ↥Λ) (k : ℕ) :
    ∑ t ∈ (Fintype.piFinset fun _ : Fin (k+1) => P).filter
        (fun t => ¬ Spaced (List.ofFn fun j => (t j).val) b.val (D*ℓ) ℓ),
        ∏ j, ENNReal.ofReal (q (t j) - s (t j)) ≤
      (((k:ℝ≥0∞)+1)^2 + ((k:ℝ≥0∞)+1)) * (27 * cellMax o i n s) *
        (∑ x ∈ P, ENNReal.ofReal (q x - s x))^k := by
  have hs1 : s ≤ 1 := hsq.trans hq
  set a : ↥Λ → ℝ≥0∞ := fun y => if y ∈ P then ENNReal.ofReal (q y - s y) else 0
  have ha (y : ↥Λ) : a y ≤ ENNReal.ofReal (1 - s y) := by
    simp only [a]
    split_ifs
    · exact ENNReal.ofReal_le_ofReal (by have h1 : q y ≤ 1 := hq y; linarith)
    · exact zero_le
  have hT : ∑ x, a x = ∑ x ∈ P, ENNReal.ofReal (q x - s x) := by
    rw [← Finset.sum_filter]; congr 1; ext; simp
  set M := 27 * cellMax o i n s
  have hclose (R : ℕ) (hR' : R ≤ 2^i) (x : Site) :
      (∑ y, if ¬ Far R x y.val then a y else 0) ≤ M := by
    rw [← Finset.sum_filter]
    have h₁ : ∑ y ∈ Finset.univ.filter (fun y : ↥Λ => ¬ Far R x y.val), a y ≤
        ∑ y ∈ P.filter (fun y => ¬ Far R x y.val), ENNReal.ofReal (1 - s y) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter _) (fun y => y ∈ P)]
      have h₂ : ∑ y ∈ (Finset.univ.filter (fun y : ↥Λ => ¬ Far R x y.val)).filter
          (fun y => y ∉ P), a y = 0 :=
        Finset.sum_eq_zero fun y hy => by simp [a,(Finset.mem_filter.mp hy).2]
      rw [h₂,add_zero]
      refine (Finset.sum_le_sum fun y _ => ha y).trans_eq ?_
      congr 1; ext y; simp [and_comm]
    exact h₁.trans (close_le hs1 hR' hP x)
  have hF (t : Fin (k+1) → ↥Λ) : (∏ l, a (t l)) = if t ∈ Fintype.piFinset (fun _ => P) then
      ∏ j, ENNReal.ofReal (q (t j) - s (t j)) else 0 := by
    split_ifs with ht
    · exact Finset.prod_congr rfl fun j _ => by simp [a,Fintype.mem_piFinset.mp ht j]
    · rw [Fintype.mem_piFinset] at ht
      push Not at ht
      obtain ⟨j,hj⟩ := ht
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [a,hj])
  have hL : ∑ t ∈ (Fintype.piFinset fun _ : Fin (k+1) => P).filter
      (fun t => ¬ Spaced (List.ofFn fun j => (t j).val) b.val (D*ℓ) ℓ),
        ∏ j, ENNReal.ofReal (q (t j) - s (t j)) =
      ∑ t : Fin (k+1) → ↥Λ, if ¬ Spaced (List.ofFn fun j => (t j).val) b.val (D*ℓ) ℓ then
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
  have hpt (t : Fin (k+1) → ↥Λ) :
      (if ¬ Spaced (List.ofFn fun j => (t j).val) b.val (D*ℓ) ℓ then ∏ l, a (t l) else 0) ≤
        ∑ p, ∑ p' ∈ Finset.univ.erase p,
          (if ¬ Far (D*ℓ+2*ℓ) (t p').val (t p).val then ∏ l, a (t l) else 0) +
        ∑ p, (if ¬ Far (2*ℓ) b.val (t p).val then ∏ l, a (t l) else 0) := by
    split_ifs with hn
    · exact zero_le
    · rcases not_spaced hℓ (by nlinarith) hn with ⟨j,j',hj,hf⟩ | ⟨j,hf⟩
      · refine le_add_right ?_
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j'))
        refine le_trans ?_ (Finset.single_le_sum (f := fun p' =>
          if ¬ Far (D*ℓ+2*ℓ) (t p').val (t j').val then ∏ l, a (t l) else 0)
          (fun _ _ => zero_le) (Finset.mem_erase.mpr ⟨hj.ne,Finset.mem_univ j⟩))
        simp [hf]
      · refine le_add_left ?_
        refine le_trans ?_ (Finset.single_le_sum (f := fun p =>
          if ¬ Far (2*ℓ) b.val (t p).val then ∏ l, a (t l) else 0) (fun _ _ => zero_le)
          (Finset.mem_univ j))
        simp [hf]
  refine (Finset.sum_le_sum fun t _ => hpt t).trans ?_
  rw [Finset.sum_add_distrib]
  have h₁ : ∑ t : Fin (k+1) → ↥Λ, ∑ p, ∑ p' ∈ Finset.univ.erase p,
      (if ¬ Far (D*ℓ+2*ℓ) (t p').val (t p).val then ∏ l, a (t l) else 0) ≤
      ((k:ℝ≥0∞)+1)^2 * (M * (∑ x, a x)^k) := by
    rw [Finset.sum_comm]
    have hp (p : Fin (k+1)) : ∑ t : Fin (k+1) → ↥Λ, ∑ p' ∈ Finset.univ.erase p,
        (if ¬ Far (D*ℓ+2*ℓ) (t p').val (t p).val then ∏ l, a (t l) else 0) ≤
        ((k:ℝ≥0∞)+1) * (M * (∑ x, a x)^k) := by
      rw [Finset.sum_comm]
      refine (Finset.sum_le_sum fun p' hp' => sum_pair_coord a
        (fun x y => ¬ Far (D*ℓ+2*ℓ) x.val y.val) (Finset.mem_erase.mp hp').1
        fun x => hclose _ hR x.val).trans ?_
      rw [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul,Nat.add_sub_cancel]
      exact mul_le_mul' (le_add_right le_rfl) le_rfl
    refine (Finset.sum_le_sum fun p _ => hp p).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
    push_cast
    rw [sq]
  have h₂ : ∑ t : Fin (k+1) → ↥Λ, ∑ p, (if ¬ Far (2*ℓ) b.val (t p).val then ∏ l, a (t l) else 0) ≤
      ((k:ℝ≥0∞)+1) * (M * (∑ x, a x)^k) := by
    rw [Finset.sum_comm]
    have hp (p : Fin (k+1)) : ∑ t : Fin (k+1) → ↥Λ,
        (if ¬ Far (2*ℓ) b.val (t p).val then ∏ l, a (t l) else 0) ≤ M * (∑ x, a x)^k := by
      rw [sum_one_coord a (fun y => ¬ Far (2*ℓ) b.val y.val) p]
      exact mul_le_mul' (hclose (2*ℓ) (le_trans (by omega) hR) b.val) le_rfl
    refine (Finset.sum_le_sum fun p _ => hp p).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    rfl
  refine (add_le_add h₁ h₂).trans_eq ?_
  rw [hT]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm
end
