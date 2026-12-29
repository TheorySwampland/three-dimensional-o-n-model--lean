module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Control.Core
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Cut

/-! Binary tails give a uniform cutoff for the tests and a common
integrable envelope for all matrix sizes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer

open Filter Matrix MeasureTheory Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Kosaki UniqueCFT.Entropy.Mutual
open scoped Matrix.Norms.L2Operator MatrixOrder Topology Kronecker

variable {C p t ε : ℝ}

theorem Soft.dominated {D : Type*} [Fintype D] [DecidableEq D] {ρ σ : Matrix D D ℝ}
    (h : Soft ρ σ C p) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hr : ρ.trace = 1) (ht : 0 < t) :
    integrand (value ρ σ) t ≤ Envelope.bound C p t :=
  Control.dominated h hρ hσ hr ht
    (fun hK hb => Cut.bound hρ hσ ht hK hb) (fun hY => Cut.low hρ hσ hr ht hY)

theorem approx (hp : 1 < p) (hC : 0 ≤ C) (ht : 0 < t) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ {D : Type*} [Fintype D] [DecidableEq D] {ρ σ : Matrix D D ℝ},
      Soft ρ σ C p → ρ.PosSemidef → σ.PosSemidef → ∀ X : Matrix D D ℝ,
      ∃ Y : Matrix D D ℝ, ‖Y‖ ≤ K ∧ objective ρ σ t X ≤ objective ρ σ t Y + ε := by
  obtain ⟨u,K,hu,hK,he,hb⟩ := Control.level hp hC ht hε
  refine ⟨K,hK,?_⟩
  intro D _ _ ρ σ h hρ hσ X
  have hm := h u hu
  rw [he] at hm
  obtain ⟨Y,hY,hx⟩ := Cut.bound hρ hσ ht hK hm X
  exact ⟨Y,hY,hx.trans (add_le_add le_rfl hb)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer
end
