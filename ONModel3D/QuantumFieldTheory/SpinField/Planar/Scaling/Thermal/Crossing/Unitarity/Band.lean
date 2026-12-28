module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Unitarity.Primary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Spectrum

/-! Finite-energy bands in the nonvacuum channels. The spin bound is
proved by stepping the cutoff down by one until the lower generators
vanish. The cutoff and the weights need not have discrete spectrum. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Unitarity

open QFTInfra.CFT
open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {A : ConformalAction 2 V}

/-- The angular decomposition on a finite energy domain. The lowering
inclusion is the spin selection rule for a vector operator. The tensor
is selected in a spectral band, without fixing its energy. -/
structure Bands (A : ConformalAction 2 V) where
  space : Sector → ℕ → ℝ → Submodule ℂ V
  positive : ∀ g l b v, v ∈ space g l b → 0 ≤ (⟪v, A.D v⟫_ℂ).re
  cutoff : ∀ g l b v, v ∈ space g l b → (⟪v, A.D v⟫_ℂ).re ≤ b * ‖v‖ ^ 2
  lower : ∀ g n b v, v ∈ space g (n+1) b → ∀ i, A.K i v ∈
    space g n (b-1) ⊔ space g (n+1) (b-1) ⊔ space g (n+2) (b-1)
  spin : ∀ g n b, space g (n+1) b ≠ ⊥ →
    ∃ T : Tensor A n, (∀ i I, T.entry i I ∈ space g (n+1) b) ∧ ∃ i I, T.entry i I ≠ 0

namespace Bands

variable (W : Bands A)

/-- The scalar lower bound is required only on the nonvacuum subspaces. -/
def Scalar : Prop := ∀ g b, b < 1 → W.space g 0 b = ⊥

private theorem negative (g : Sector) (l : ℕ) {b : ℝ} (hb : b < 0) : W.space g l b = ⊥ := by
  apply eq_bot_iff.mpr
  intro v hv
  rw [Submodule.mem_bot]
  by_contra hn
  have hs := (W.positive g l b v hv).trans (W.cutoff g l b v hv)
  exact hb.not_ge (nonneg_of_mul_nonneg_left hs (sq_pos_of_pos (norm_pos_iff.mpr hn)))

private theorem step (h : Relations A) (g : Sector) (n : ℕ) {b : ℝ}
    (hb : b < (n:ℝ)+2)
    (h₀ : W.space g n (b-1) = ⊥) (h₁ : W.space g (n+1) (b-1) = ⊥)
    (h₂ : W.space g (n+2) (b-1) = ⊥) :
    W.space g (n+1) b = ⊥ := by
  by_contra hne
  obtain ⟨T, hT, hn⟩ := W.spin g n b hne
  have hp : T.Primary := by
    intro i j I
    simpa only [h₀, h₁, h₂, bot_sup_eq, Submodule.mem_bot] using
      W.lower g n b _ (hT j I) i
  exact hb.not_ge (T.energy h hp (fun j I => W.cutoff g (n+1) b _ (hT j I)) hn)

/-- Exclude primaries and descendants below the spin-dependent cutoff
simultaneously, including at nonintegral energies. -/
theorem empty (h : Relations A) (hs : W.Scalar) (g : Sector) (l : ℕ) {b : ℝ}
    (hb : b < (l:ℝ)+1) : W.space g l b = ⊥ := by
  obtain ⟨N,hN⟩ := exists_nat_gt b
  induction N generalizing l b with
  | zero =>
    rw [Nat.cast_zero] at hN
    exact W.negative g l hN
  | succ N ih =>
    cases l with
    | zero =>
      rw [Nat.cast_zero, zero_add] at hb
      exact hs g b hb
    | succ l =>
      rw [Nat.cast_succ] at hb hN
      have h' : b-1 < (N:ℝ) := by linarith
      refine W.step h g l (by linarith) (ih l ?_ h') (ih (l+1) ?_ h') (ih (l+2) ?_ h')
      all_goals push_cast; linarith

end Bands

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Unitarity
