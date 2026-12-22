module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Grid
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A positive linear functional suffices for weighted grid estimates.
The coefficient B may contain one factor from a remote endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg

open Encounter
open scoped Classical

variable {Ω : Type*} {A : Finset Site} {m l L R : ℕ} {B ρ : ℝ} {o : Site}
  {w : Site → Ω → ℝ} {W : (Ω → ℝ) →ₗ[ℝ] ℝ}

/-- One moment bound on the diagonal and one away from all pairwise
diagonals. The distance hypothesis is used only up to the cutoff R. -/
structure Marked (W : (Ω → ℝ) →ₗ[ℝ] ℝ) (w : Site → Ω → ℝ)
    (A : Finset Site) (m R : ℕ) (ρ B : ℝ) : Prop where
  nonneg : ∀ x ∈ A, 0 ≤ w x
  single : ∀ x ∈ A, W (w x ^ m) ≤ B
  apart : ∀ l : ℕ, 1 ≤ l → l ≤ R → ∀ t : Fin m → Site, (∀ i, t i ∈ A) →
    Pairwise (fun i j => (l : ℝ) ≤ dist (t i) (t j)) →
    W (∏ i, w (t i)) ≤ B * ((l : ℝ)^(-ρ))^m

theorem Marked.mono (h : Marked W w A m R ρ B) {D : Finset Site} (hD : D ⊆ A) :
    Marked W w D m R ρ B :=
  ⟨fun x hx => h.nonneg x (hD hx), fun x hx => h.single x (hD hx),
    fun l hl hr t ht => h.apart l hl hr t (fun i => hD (ht i))⟩

theorem Marked.tuple_bound (h : Marked W w A m R ρ B) (hB : 0 ≤ B)
    (hl : 1 ≤ l) (hr : l ≤ R) :
    W (fun s => tuples A m l (fun x => w x s)) ≤
      (A.card : ℝ)^m * (B * ((l : ℝ)^(-ρ))^m) := by
  let G (t : Fin m → A) : Ω → ℝ :=
    if separated l t then ∏ i, w (t i).val else 0
  have he : (fun s => tuples A m l (fun x => w x s)) = ∑ t, G t := by
    funext s
    rw [Finset.sum_apply]
    unfold tuples
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : separated l t <;> simp [G,ht,Finset.prod_apply]
  rw [he,map_sum]
  have hh : ∀ t, W (G t) ≤ B * ((l : ℝ)^(-ρ))^m := by
    intro t
    unfold G
    split
    · next ht => exact h.apart l hl hr (fun i => (t i).val) (fun i => (t i).property) ht
    · rw [map_zero]
      positivity
  have hu := Finset.sum_le_sum (s := Finset.univ) fun t _ => hh t
  rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow] at hu

theorem Marked.base (h : Marked W w A m R ρ B) (hW : Monotone W)
    (hm : 0 < m) (hB : 0 ≤ B) (hA : A ⊆ cube o 3) :
    W ((∑ x ∈ A, w x)^m) ≤ 27^m * (27 * B) := by
  have hc : (A.card : ℝ) ≤ 27 := by
    have hh := Finset.card_le_card hA
    rw [cube_card] at hh
    norm_num at hh
    exact_mod_cast hh
  have he : (∑ x ∈ A, w x)^m ≤ (A.card : ℝ)^m • (∑ x ∈ A, (w x)^m) := by
    intro s
    simpa only [Pi.pow_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      finite_power (g := fun x => w x s) (fun x hx => h.nonneg x hx s) hm
  have hw := hW he
  rw [map_smul,smul_eq_mul,map_sum] at hw
  have hu := Finset.sum_le_sum h.single
  rw [Finset.sum_const,nsmul_eq_mul] at hu
  refine hw.trans ((mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_)
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hc _)
    (mul_le_mul_of_nonneg_right hc hB) (by positivity) (by positivity)

theorem Marked.step (h : Marked W w A m R ρ B) (hW : Monotone W)
    (hB : 0 ≤ B) (hl : 1 ≤ l) (hr : l ≤ R) (hA : A ⊆ cube o (3 * (L*l)))
    {T : ℝ} (hc : ∀ i : Fin 3 → Fin (3*L),
      W ((∑ x ∈ window A o l i, w x)^m) ≤ T) :
    W ((∑ x ∈ A, w x)^m) ≤
      (2 * (m : ℝ)) ^ m * ((3 * (L:ℝ))^3 * T) +
      2 ^ m * (((3 * ((L : ℝ)*l))^3)^m * (B * ((l : ℝ)^(-ρ))^m)) := by
  have he : (∑ x ∈ A, w x)^m ≤
      (2 * (m : ℝ)) ^ m • (∑ i : Fin 3 → Fin (3*L), (∑ x ∈ window A o l i, w x)^m) +
      (2:ℝ) ^ m • (fun s => tuples A m l (fun x => w x s)) := by
    intro s
    simpa only [Pi.pow_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      grid_step (f := fun x => w x s) (fun x hx => h.nonneg x hx s) hl hA m
  have hw := hW he
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,map_sum] at hw
  have hu := Finset.sum_le_sum (s := Finset.univ) fun i _ => hc i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] at hu
  refine hw.trans (add_le_add (mul_le_mul_of_nonneg_left hu (by positivity))
    (mul_le_mul_of_nonneg_left ((h.tuple_bound hB hl hr).trans ?_) (by positivity)))
  have hd := Finset.card_le_card hA
  rw [cube_card] at hd
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hd) _) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg
end
