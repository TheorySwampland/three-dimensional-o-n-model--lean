module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Tensor.Gram

/-! Orthogonal rotations in the latent Gaussian coordinates preserve
the full block covariance. Choose the next direction to annul the
first variation of the real residual. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Tensor

open Finset Function Large.Wick
open Stiffness.Predict (dot read lifted lift avg rms state Bessel Fits coordinate)
open scoped ComplexConjugate

variable {τ κ Ω : Type*} [Fintype κ]

open Stiffness.Predict (tilt_step tilt_linear exists_rotation)

theorem piece_rotate (ζ : Ω → τ → κ → ℝ) (y : Column τ κ) (f g : κ → ℝ)
    (F : List (κ → ℝ)) {c s : ℝ} (hc : c ^ 2 + s ^ 2 = 1) (σ : Ω) (a b : τ) :
    piece ζ y (f :: g :: F) σ a b =
      piece ζ y ((fun k => -s*f k + c*g k) :: F) σ a b +
        read (ζ σ) (y.image (fun k => c*f k + s*g k)) a *
          read (ζ σ) (y.image (fun k => c*f k + s*g k)) b := by
  simp only [piece_cons, Column.read_linear]
  linear_combination (-(read (ζ σ) (y.image f) a * read (ζ σ) (y.image f) b +
    read (ζ σ) (y.image g) a * read (ζ σ) (y.image g) b)) * hc

variable [DecidableEq τ] (ρ : (Ω → Finset (τ ⊕ τ) → ℂ) →ₗ[ℝ] ℝ)
  (p : Ω → Finset (τ ⊕ τ) → ℂ)

omit [Fintype κ] in
theorem phase (x : Ω → τ → ℝ) : ∃ e : ℂ, ‖e‖ = 1 ∧
    ρ (fun σ => tilt (step e (x σ)) (p σ)) = 0 := by
  obtain ⟨c, s, hcs, h₀⟩ := exists_rotation (ρ fun σ => tilt (step 1 (x σ)) (p σ))
    (ρ fun σ => tilt (step Complex.I (x σ)) (p σ))
  let e : ℂ := ⟨c, s⟩
  have he : ‖e‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
    linarith
  refine ⟨e, (pow_eq_one_iff_of_nonneg (norm_nonneg e) two_ne_zero).mp he, ?_⟩
  have h : (fun σ => tilt (step e (x σ)) (p σ)) =
      c • (fun σ => tilt (step 1 (x σ)) (p σ)) +
      s • (fun σ => tilt (step Complex.I (x σ)) (p σ)) :=
    funext fun σ => tilt_step e (x σ) (p σ)
  rw [h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  exact h₀

theorem rotation (ζ : Ω → τ → κ → ℝ) (y : Column τ κ) (f g : κ → ℝ) :
    ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧
      ρ (fun σ => tilt (step 1 (read (ζ σ) (y.image (fun k => c*f k + s*g k)))) (p σ)) = 0 := by
  let x (f : κ → ℝ) (σ : Ω) := read (ζ σ) (y.image f)
  obtain ⟨c, s, hcs, h₀⟩ := exists_rotation (ρ fun σ => tilt (step 1 (x f σ)) (p σ))
    (ρ fun σ => tilt (step 1 (x g σ)) (p σ))
  refine ⟨c, s, hcs, ?_⟩
  have h : (fun σ => tilt (step 1 (read (ζ σ) (y.image (fun k => c*f k + s*g k)))) (p σ)) =
      c • (fun σ => tilt (step 1 (x f σ)) (p σ)) +
      s • (fun σ => tilt (step 1 (x g σ)) (p σ)) := by
    funext σ
    rw [show read (ζ σ) (y.image (fun k => c*f k + s*g k)) =
      fun a => c * x f σ a + s * x g σ a from funext (y.read_linear (ζ σ) c s f g)]
    exact tilt_linear c s _ _ (p σ)
  rw [h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  exact h₀

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Tensor
end
