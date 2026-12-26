module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick.Positive
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Gaussian.Result

/-! Averaging the replicated signs with the on-site damping left in the integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick

open Finset Function MeasureTheory Filter Stiffness Stiffness.Predict Large.Wick Large.Radial
open LeeYang (prior)
open scoped InnerProductSpace Topology

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+}
  {J : V → V → ℝ} {h : V → SpinSpace N} {B : V → Matrix (Fin N) (Fin N) ℝ}

variable {d : V → ℝ} {τ : Type} [Fintype τ] [DecidableEq τ]
  {G : V × Fin N → V × Fin N → ℝ}

variable (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y)
  (hd : ∀ y, rate J y < d y) (hB : ∀ x, (B x).PosSemidef)
include hJ hJ0 hd hB


theorem moments_amplitude
    (hG : ∀ u w : V × Fin N → ℝ, (∀ x k, d x * u (x,k) + (∑ l, B x k l * u (x,l)) -
      ∑ y, J x y * u (y,k) = w (x,k)) → ∀ x, u x = ∑ y, G x y * w y)
    (hGs : ∀ x y, G x y = G y x) (π : τ → V) {S T : Finset τ} (hT : T ⊆ S) (u : τ → Fin N → ℝ)
    (f : (V → SpinSpace N) → ℝ) (X : Finset (τ ⊕ τ))
    (hX : ∀ (σ : τ → Fin N → ℤˣ) (ξ : V × Fin N → ℝ),
      ∏ s ∈ X, dot (reading S u σ (base s)) (gather ξ (π (base s))) =
        (∏ a ∈ T, dot (reading S u σ a) (gather ξ (π a)) ^ 2) * f (gather ξ)) :
    Tensor.moments S u (offset π G (flatten h)) (pullback π G) X *
        FixedCenter.Large.Wick.expect (tensor (Fin N) J) (fun p => d p.1)
          (fun ξ => Real.exp (linear (flatten h) ξ) * Gaussian.damp B ξ) =
      (area N / 2) ^ Fintype.card V * moment d π T (weighted J h (weight B) f) := by
  let l : V × Fin N → ℝ := flatten h
  let c (σ : τ → Fin N → ℤˣ) (s : τ ⊕ τ) : V × Fin N → ℝ :=
    place (π (base s)) (reading S u σ (base s))
  let b := offset π G l
  let C := pullback π G
  let d' (p : V × Fin N) : ℝ := d p.1
  let E (f : (V × Fin N → ℝ) → ℝ) : ℝ := FixedCenter.Large.Wick.expect (tensor (Fin N) J) d' f
  have hd' : ∀ p : V × Fin N, rate (tensor (Fin N) J) p < d' p := fun p => by
    rw [rate_tensor]
    exact hd p.1
  let E₀ := E fun ξ => Real.exp (linear l ξ) * Gaussian.damp B ξ
  have hE (σ) (X : Finset (τ ⊕ τ)) : E (Gaussian.tilted B (c σ) l X) = Tensor.pairing S u b C σ X * E₀ := by
    have h1 := Gaussian.expect_tilted hJ hJ0 hd hB hG (c σ) l
      (fun _ _ => gram_swap hGs _ _) X
    have h2 : Gaussian.tilted B (c σ) l ∅ = fun ξ => Real.exp (linear l ξ) * Gaussian.damp B ξ := by
      funext ξ
      simp [Gaussian.tilted, tilted]
    rw [h2] at h1
    have e1 : (fun s => gram G (c σ s) l) =
        fun s => read (reading S u σ) b (base s) := funext fun s => place_left _ _ l
    have e2 : (fun s t => gram G (c σ s) (c σ t)) = fun s t =>
        ∑ k, ∑ m, reading S u σ (base s) k * C (base s,k) (base t,m) *
          reading S u σ (base t) m :=
      funext fun s => funext fun t => place_both _ _ _ _
    rw [e1, e2] at h1
    exact h1
  -- The average over the signs of a product with squares at the slots of `T`.
  let A := (area N / 2) ^ Fintype.card V
  have h1 (σ) (ξ) : Gaussian.tilted B (c σ) l X ξ = (∏ a ∈ T, dot (reading S u σ a) (gather ξ (π a)) ^ 2) *
      f (gather ξ) * Real.exp (linear l ξ) * Gaussian.damp B ξ := by
    rw [Gaussian.tilted, tilted, ← hX]
    refine congrArg (· * _) ?_
    refine congrArg (· * _) (prod_congr rfl fun s _ => ?_)
    exact linear_place _ _ ξ
  have h2 : (fun ξ => avg fun σ => Gaussian.tilted B (c σ) l X ξ) = fun ξ : V × Fin N → ℝ =>
      (∏ a ∈ T, ∑ k, ξ (π a, k) ^ 2) * (f (gather ξ) * weight B (gather ξ)) * Real.exp (linear l ξ) := by
    funext ξ
    have h3 := avg_square hT u fun a => (gather ξ (π a)).ofLp
    have h4 (σ) : Gaussian.tilted B (c σ) l X ξ = (f (gather ξ) * Real.exp (linear l ξ) * Gaussian.damp B ξ) *
        ∏ a ∈ T, dot (reading S u σ a) (gather ξ (π a)) ^ 2 := by rw [h1]; ring
    simp only [h4]
    rw [avg_const_mul, h3]
    have he : weight B (gather ξ) = Gaussian.damp B ξ := rfl
    rw [he]
    simp only [gather, WithLp.ofLp_toLp]
    ring
  have ht (σ) := Gaussian.tame_tilted hB (c σ) l X
  have h5 : Tame (fun _ => 0) fun ξ => avg fun σ => Gaussian.tilted B (c σ) l X ξ := by
    have := (Tame.sum (fun _ => le_rfl) univ fun σ _ => ht σ).const_mul
      (Fintype.card (τ → Fin N → ℤˣ) : ℝ)⁻¹
    simpa only [avg, div_eq_inv_mul] using this
  have h6 : Tensor.moments S u b C X * E₀ = E fun ξ => avg fun σ => Gaussian.tilted B (c σ) l X ξ := by
    have h7 : (fun ξ => avg fun σ => Gaussian.tilted B (c σ) l X ξ) = fun ξ =>
        (Fintype.card (τ → Fin N → ℤˣ) : ℝ)⁻¹ * ∑ σ, Gaussian.tilted B (c σ) l X ξ := by
      funext ξ
      rw [avg, div_eq_inv_mul]
    simp only [E]
    rw [h7, expect_const_mul, expect_sum (tensor_comm hJ) (tensor_nonneg hJ0) hd' _ fun σ _ => ht σ]
    have h8 (σ) : FixedCenter.Large.Wick.expect (tensor (Fin N) J) d' (Gaussian.tilted B (c σ) l X) = _ := hE σ X
    simp only [h8]
    rw [Tensor.moments, avg, ← sum_mul]
    ring
  rw [h6]
  rw [h2] at h5 ⊢
  exact expect_shell (f := fun y => f y * weight B y) hJ hJ0 hd π T h5

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick
end
