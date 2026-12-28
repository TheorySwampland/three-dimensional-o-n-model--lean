module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Integral
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Retain the volume of a sparse set when applying the separated
tuple estimate. Charging a fraction of the volume to the coefficient
changes the exponent in the grid induction by three times that fraction. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh

open NonGaussian.Encounter NonGaussian.NearLeg
open scoped Classical

variable {Ω : Type*} {A : Finset Site} {m l L R : ℕ} {B ρ θ M : ℝ} {o : Site}
    {w : Site → Ω → ℝ} {W : (Ω → ℝ) →ₗ[ℝ] ℝ}

theorem fraction {c u l : ℝ} (hc : c ≤ M) (hu : 1 ≤ u) (hl : 0 < l)
    (hv : c ≤ (u*l)^3) (hm : 0 ≤ M) (ht : 0 ≤ θ) (ht' : θ ≤ 1) :
    c ≤ (u*l)^3 * (M/l^3)^θ := by
  rcases le_total (M/l^3) 1 with h|h
  · have he : M ≤ (u*l)^3 * (M/l^3) := by
      rw [mul_pow,mul_assoc,mul_div_cancel₀ _ (by positivity)]
      exact le_mul_of_one_le_left hm (one_le_pow₀ hu)
    exact hc.trans (he.trans (mul_le_mul_of_nonneg_left
      (Real.self_le_rpow_of_le_one (by positivity) h ht') (by positivity)))
  exact hv.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow h ht))

theorem tuple_price (ht : 0 ≤ θ) (ht' : θ ≤ 1) (hc : (A.card:ℝ) ≤ M)
    (ha : A ⊆ cube o (3 * (L*l))) (hu : 1 ≤ L) (hl : 1 ≤ l) (hB : 0 ≤ B) :
    (A.card:ℝ)^m * (B * ((l:ℝ)^(-ρ))^m) ≤
      ((3 * ((L:ℝ)*l))^3)^m * ((B * (M^θ)^m) * ((l:ℝ)^(-(ρ+3*θ)))^m) := by
  have hv : (A.card:ℝ) ≤ (3 * ((L:ℝ)*l))^3 := by
    have he := Finset.card_le_card ha
    rw [cube_card] at he
    exact_mod_cast he
  have hm := (Nat.cast_nonneg _).trans hc
  have h₁ : 1 ≤ 3 * (L:ℝ) := by exact_mod_cast (show 1 ≤ 3*L by omega)
  have hf := fraction hc h₁ (show 0 < (l:ℝ) by positivity)
    (by rwa [mul_assoc]) hm ht ht'
  have he : (M / (l:ℝ)^3)^θ * (l:ℝ)^(-ρ) = M^θ * (l:ℝ)^(-(ρ+3*θ)) := by
    rw [Real.div_rpow hm (by positivity),div_eq_mul_inv,← Real.rpow_natCast_mul (by positivity),
      ← Real.rpow_neg (by positivity),mul_assoc,← Real.rpow_add (by positivity)]
    norm_num
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hf m)
    (by positivity : 0 ≤ B * ((l:ℝ)^(-ρ))^m)).trans_eq ?_
  rw [mul_assoc 3,mul_pow _ ((M / (l:ℝ)^3)^θ)]
  calc
    _ = ((3 * ((L:ℝ)*l))^3)^m * B * ((M / (l:ℝ)^3)^θ * (l:ℝ)^(-ρ))^m := by ring
    _ = _ := by rw [he]; ring

theorem sparse_step (h : Marked W w A m R ρ B) (hW : Monotone W)
    (hB : 0 ≤ B) (hl : 1 ≤ l) (hr : l ≤ R) (ha : A ⊆ cube o (3 * (L*l)))
    (ht : 0 ≤ θ) (ht' : θ ≤ 1) (hc : (A.card:ℝ) ≤ M) (hu : 1 ≤ L)
    {T : ℝ} (hh : ∀ i : Fin 3 → Fin (3*L),
      W ((∑ x ∈ window A o l i, w x)^m) ≤ T) :
    W ((∑ x ∈ A, w x)^m) ≤
      (2 * (m : ℝ)) ^ m * ((3 * (L:ℝ))^3 * T) +
      2 ^ m * (((3 * ((L:ℝ)*l))^3)^m * ((B * (M^θ)^m) * ((l:ℝ)^(-(ρ+3*θ)))^m)) := by
  have he : (∑ x ∈ A, w x)^m ≤
      (2 * (m : ℝ)) ^ m • (∑ i : Fin 3 → Fin (3*L), (∑ x ∈ window A o l i, w x)^m) +
      (2:ℝ) ^ m • (fun s => tuples A m l (fun x => w x s)) := by
    intro s
    simpa only [Pi.pow_apply, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      grid_step (f := fun x => w x s) (fun x hx => h.nonneg x hx s) hl ha m
  have hw := hW he
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,map_sum] at hw
  have hi := Finset.sum_le_sum (s := Finset.univ) fun i _ => hh i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] at hi
  exact hw.trans (add_le_add (mul_le_mul_of_nonneg_left hi (by positivity))
    (mul_le_mul_of_nonneg_left ((h.tuple_bound hB hl hr).trans
      (tuple_price ht ht' hc ha hu hl hB)) (by positivity)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh
