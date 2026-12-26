module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Linear.Basic

/-! First sample the sites and then average over a separate replica
choice for each occurrence. The two finite averages are linear even
for signed site weights. Probability weights also preserve bounds. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection

open Cloud (Prob Picks)
open Replica.Free (Dose Legs)
open Replica.Probe (assign assign_length mem_assign)
open List (replicate)

theorem fold_add (x : Dose) (n : ℕ) (F G : Legs → ℝ) :
    fold x n (fun p => F p + G p) = fold x n F + fold x n G := by
  simp only [fold, Finset.sum_add_distrib, add_div, Cloud.sample_add]

theorem fold_sub (x : Dose) (n : ℕ) (F G : Legs → ℝ) :
    fold x n (fun p => F p - G p) = fold x n F - fold x n G := by
  simp only [fold, Finset.sum_sub_distrib, sub_div, Cloud.sample_sub]

theorem fold_const_mul (x : Dose) (n : ℕ) (c : ℝ) (F : Legs → ℝ) :
    fold x n (fun p => c * F p) = c * fold x n F := by
  simp only [fold, ← Finset.mul_sum, mul_div_assoc, Cloud.sample_const_mul]

theorem fold_mul (x : Dose) (n : ℕ) (F : Legs → ℝ) (c : ℝ) :
    fold x n (fun p => F p * c) = fold x n F * c := by
  simpa only [mul_comm c] using fold_const_mul x n c F

theorem fold_div (x : Dose) (n : ℕ) (F : Legs → ℝ) (c : ℝ) :
    fold x n (fun p => F p / c) = fold x n F / c := by
  simp only [div_eq_mul_inv, fold_mul]

theorem fold_sum {I : Type*} (x : Dose) (n : ℕ) (s : Finset I) (F : I → Legs → ℝ) :
    fold x n (fun p => ∑ i ∈ s, F i p) = ∑ i ∈ s, fold x n (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fold, Cloud.sample_zero]
  | @insert i s hi ih => simp only [Finset.sum_insert hi, fold_add, ih]

theorem fold_comm (x : Dose) (n : ℕ) (y : Dose) (m : ℕ) (F : Legs → Legs → ℝ) :
    fold x n (fun p => fold y m (F p)) = fold y m (fun q => fold x n (fun p => F p q)) := by
  rw [fold, ← Cloud.sum_draw, Cloud.sum]
  conv_rhs =>
    arg 3
    ext q
    rw [fold, ← Cloud.sum_draw, Cloud.sum]
  simp only [fold_sum, fold_const_mul, fold_div]

variable {x : Dose} {n : ℕ} {F G : Legs → ℝ}

private theorem supports {p : List Site} (hp : Picks (replicate n x) p)
    (σ : Fin p.length → Bool) : ∀ l ∈ assign p σ, l.2 ∈ x.support := by
  intro l hl
  obtain ⟨v,hv,hi⟩ := hp.mem (mem_assign hl)
  rwa [List.eq_of_mem_replicate hv] at hi

private theorem probability (hx : Prob x) (n : ℕ) : Cloud.Probability (replicate n x) := by
  intro v hv
  rwa [List.eq_of_mem_replicate hv]

theorem fold_const (hx : Prob x) (n : ℕ) (c : ℝ) : fold x n (fun _ => c) = c := by
  refine Eq.trans ?_ (Cloud.sample_const (probability hx n) c)
  refine Cloud.sample_congr fun p _ => ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_left₀]
  positivity

theorem fold_congr (h : ∀ p : Legs, p.length = n → (∀ l ∈ p, l.2 ∈ x.support) → F p = G p) :
    fold x n F = fold x n G := by
  unfold fold
  refine Cloud.sample_congr fun p hp => congrArg (fun t : ℝ => t / 2^p.length) ?_
  exact Finset.sum_congr rfl fun σ _ =>
    h _ ((assign_length p σ).trans (hp.length_eq.trans List.length_replicate)) (supports hp σ)

theorem fold_mono (hx : Prob x)
    (h : ∀ p : Legs, p.length = n → (∀ l ∈ p, l.2 ∈ x.support) → F p ≤ G p) :
    fold x n F ≤ fold x n G := by
  unfold fold
  refine Cloud.sample_mono (probability hx n).pos fun p hp =>
    div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ _ => ?_) (by positivity)
  exact h _ ((assign_length p σ).trans (hp.length_eq.trans List.length_replicate)) (supports hp σ)

theorem fold_bound (hx : Prob x) {ε : ℝ}
    (he : ∀ p : Legs, p.length = n → (∀ l ∈ p, l.2 ∈ x.support) → |F p - G p| ≤ ε) :
    |fold x n F - fold x n G| ≤ ε := by
  rw [← fold_sub, abs_le]
  exact ⟨(fold_const hx n (-ε)).symm.trans_le
    (fold_mono hx fun p hp hs => (abs_le.mp (he p hp hs)).1),
    (fold_mono hx fun p hp hs => (abs_le.mp (he p hp hs)).2).trans_eq (fold_const hx n ε)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection
