module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Oblique.Update
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Oblique.Expansion
import Mathlib.Tactic.Ring

/-! The tilted finite-noise record is a positive semidefinite penalty
and a real source, as required for the real-field comparison in
`anisotropy/virtual.md`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Oblique

open scoped InnerProductSpace

variable {V T : Type} [Fintype V] {N : ℕ+}
  {B : V → Matrix (Fin N) (Fin N) ℝ} {g : (V → SpinSpace N) → ℝ} {C : ℝ}

theorem weight_update [DecidableEq V] {I : Type} [Fintype I]
    (B : V → Matrix (Fin N) (Fin N) ℝ) (p : I → V) (z : I → SpinSpace N) (y : V → SpinSpace N) :
    Wick.weight (update B p z) y =
      Wick.weight B y * Real.exp (-(∑ i, ⟪z i, y (p i)⟫_ℝ^2) / 2) := by
  rw [Wick.weight, Wick.weight, Gaussian.damp, Gaussian.damp, cost_update, ← Real.exp_add]
  congr 1
  ring

theorem test_eq [DecidableEq V] (hg : ∀ y, g y = C * Wick.weight B y)
    (ℓ : T → V) (b c : Fin N) (S : Finset T) (x d v : S → ℝ) (t : ℝ) (y : V → SpinSpace N) :
    test g ℓ c S x y * Real.exp (t * D ℓ b c S x d v y - t ^ 2 / 2 * R ℓ b S v y) =
      C * Noise.phi S 0 x *
        Wick.weight (update B (fun i : S => ℓ i) (direction b c S v t)) y *
        Real.exp (∑ j, ⟪collect (fun i : S => ℓ i) (source b c S x d v t) j, y j⟫_ℝ) := by
  rw [test, mul_assoc, phi_eq, hg y, inner_collect, weight_update]
  ring

theorem exists_weight (hB : ∀ i, (B i).PosSemidef) (hg : ∀ y, g y = C * Wick.weight B y)
    (ℓ : T → V) (b c : Fin N) (S : Finset T) (x d v : S → ℝ) (t : ℝ) :
    ∃ C' : ℝ, ∃ B' : V → Matrix (Fin N) (Fin N) ℝ, ∃ u : V → SpinSpace N,
      (∀ i, (B' i).PosSemidef) ∧ ∀ y,
        test g ℓ c S x y * Real.exp (t * D ℓ b c S x d v y - t ^ 2 / 2 * R ℓ b S v y) =
          C' * Wick.weight B' y * Real.exp (∑ i, ⟪u i, y i⟫_ℝ) := by
  classical
  exact ⟨C * Noise.phi S 0 x, _, _, positive_update hB _ _, test_eq hg ℓ b c S x d v t⟩

theorem exists_weight_pos (hB : ∀ i, (B i).PosSemidef) (hg : ∀ y, g y = C * Wick.weight B y)
    (hC : 0 < C) (ℓ : T → V) (b c : Fin N) (S : Finset T) (x d v : S → ℝ) (t : ℝ) :
    ∃ C' : ℝ, 0 < C' ∧ ∃ B' : V → Matrix (Fin N) (Fin N) ℝ, ∃ u : V → SpinSpace N,
      (∀ i, (B' i).PosSemidef) ∧ ∀ y,
        test g ℓ c S x y * Real.exp (t * D ℓ b c S x d v y - t ^ 2 / 2 * R ℓ b S v y) =
          C' * Wick.weight B' y * Real.exp (∑ i, ⟪u i, y i⟫_ℝ) := by
  classical
  exact ⟨C * Noise.phi S 0 x, mul_pos hC (Noise.phi_pos _ _ _), _, _,
    positive_update hB _ _, test_eq hg ℓ b c S x d v t⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Oblique
end
