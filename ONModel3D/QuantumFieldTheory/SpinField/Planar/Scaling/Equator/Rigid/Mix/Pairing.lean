module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Mix.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Mix.Estimate
import Mathlib.Tactic.Ring

/-! A finite collection of two-vector estimates suffices for the
Gram comparison. In the lower estimate the affine correction is taken
only on real parts, and its constant vanishes at the first diagonal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip.Mix

open Complex MeasureTheory
open scoped Real InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

structure Pairing (A : ClosedSubmodule ℝ H) (ξ : H) (σ : Measure ℝ) (w ψ : ℝ → ℝ)
    (L s c δ : ℝ) where
  X : Fin 4 → ℂ → H
  V : Fin 4 → H
  jet : Jet δ
  center : X 0 0 = ξ
  norm : ‖X 0 0‖^2 = square σ w s
  admits : Endpoint A (X 0 0)
  bounded : ∀ i, Half.Bounded (X i)
  member : ∀ i, ∀ u : ℝ, X i u ∈ A
  derivative : ∀ i, HasDerivAt (fun u : ℝ => X i u) (V i) 0
  lead : L - δ * square σ w s ≤ (⟪X 0 0, V 0⟫_ℂ).im
  phase : |(⟪X 0 0, X 1 0⟫_ℂ).im - square σ w s| ≤ δ * square σ w s
  band : |(⟪X 0 0, X 3 0⟫_ℂ).im -
    ∫ x, w (s + Real.log x) * ψ (s + Real.log x) ∂σ| ≤ δ * square σ w s
  diameter : ∀ u : ℝ, ∀ k : Index,
    |(⟪X k.1 u, X k.2 u⟫_ℂ).re - (lowerMatrix σ w ψ s c (base u) k).re -
      square σ w s * (jet.value k + base u * jet.tangent k)| ≤
        square σ w s * δ * base u ^ 2 / 16
  arc : ∀ u : ℝ, ∀ k : Index,
    ‖⟪X k.1 (u + π * I), X k.2 (u + π * I)⟫_ℂ - upperMatrix σ w ψ s c (ratio u) k‖ ≤
      square σ w s * δ / 16

variable {A : ClosedSubmodule ℝ H} {ξ : H} {σ : Measure ℝ} {w ψ : ℝ → ℝ}
    {L s c δ M : ℝ}

def Pairing.frame (h : Pairing A ξ σ w ψ L s c δ)
    (hs : Spectrum σ w) (hp : Continuous ψ) (hm : ∀ x, |ψ x| ≤ M) :
    Frame A ξ (square σ w s) L (profile σ w) (posterior σ w ψ) s c M δ := by
  refine ⟨h.X, h.V, h.jet, h.center, h.norm, h.admits, h.bounded, h.member,
    h.derivative, h.lead, h.phase, ?_, ?_, ?_⟩
  · rw [posterior, mul_div_cancel₀ _ (hs.square_pos s).ne']
    exact h.band
  · intro u z hz
    have he := contract_estimate_real (G := entries (fun i => h.X i u))
      (K := lowerMatrix σ w ψ s c (base u) + square σ w s • h.jet.table (base u))
      (δ := square σ w s * δ * base u^2) z hz (by
        intro k
        simpa only [entries, Pi.add_apply, Pi.smul_apply, add_re, Jet.table,
          smul_re, smul_eq_mul, ofReal_re, ← sub_sub] using h.diameter u k)
    rw [contract_entries, contract_add, contract_smul, h.jet.contract _ z hz] at he
    refine he.trans ?_
    have ht := lowerMatrix_le hs hp hm s c (base u) z
    exact (add_le_add (add_le_add ht le_rfl) le_rfl).trans_eq (by ring)
  intro u z
  have he := contract_estimate (G := entries (fun i => h.X i (u + π * I)))
    (K := upperMatrix σ w ψ s c (ratio u)) (δ := square σ w s * δ) z (h.arc u)
  rw [contract_entries] at he
  exact he.trans ((add_le_add (upperMatrix_le hs hp hm s c (ratio u) z) le_rfl).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip.Mix
end
