module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Fold.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Turn

/-! Simultaneous partial traces along the other three reflection axes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance

open Matrix

open Optimize (D E F G twice copies)
open scoped MatrixOrder Kronecker

variable {I : Type} {c : ℝ}

theorem bring_permute (e : D I ≃ D I) (P : Matrix (E I) (E I) ℝ) :
    permute (bring e) P = opened (permute (e.prodCongr e) P) := rfl

theorem bring_fixed (e : D I ≃ D I) (A : Matrix I I ℝ)
    (he : permute e (twice A) = twice A) :
    permute (bring e) (twice (twice A)) = twice (twice A) := by
  rw [bring_permute]
  unfold twice at *
  rw [permute_kron,he,opened_kron]

theorem exchange_fixed (A : Matrix I I ℝ) :
    permute (exchange I) (twice (twice A)) = twice (twice A) :=
  opened_kron A A

theorem face_fixed (j : Fin 4) (A : Matrix I I ℝ) :
    permute (face I j) (copies A) = copies A := by
  match j with
  | 0 => rfl
  | 1 => exact exchange_fixed (twice (twice A))
  | 2 => exact bring_fixed _ (twice (twice A)) (exchange_fixed (twice A))
  | 3 => exact bring_fixed _ (twice (twice A)) (bring_fixed _ (twice A) (exchange_fixed A))

variable [Fintype I] [DecidableEq I]

theorem Expansion.inner {P : Matrix (E I) (E I) ℝ} {e : D I ≃ D I}
    (h : Expansion (permute (bring e) P) c) :
    Expansion (permute e (sndTrace P)) c := by
  rw [bring_permute] at h
  rw [← sndTrace_permute e e]
  exact h.reduce

theorem four_of_faces {P : Matrix (G I) (G I) ℝ}
    (h : ∀ j, Expansion (permute (face I j) P) c) : Four P c := by
  have h₁ : Expansion (opened P) c := h 1
  have h₂ : Expansion (permute (bring (exchange (D I))) P) c := h 2
  have h₃ : Expansion (permute (bring (bring (exchange I))) P) c := h 3
  have h₂' : Expansion (opened (sndTrace P)) c := h₂.inner
  have h₃' : Expansion (opened (sndTrace (sndTrace P))) c := h₃.inner.inner
  exact ⟨h 0,h₁.reduce,h₂'.reduce,h₃'.reduce⟩

theorem face_tilt (j : Fin 4) (h : Matrix I I ℝ) (P : Matrix (G I) (G I) ℝ) :
    let V := twice (twice (twice (CFC.sqrt h)))
    permute (face I j) (Optimize.tilt P h) =
      (Optimize.price P h)⁻¹ • ((V ⊗ₖ V) * permute (face I j) P * (V ⊗ₖ V)) := by
  intro V
  rw [Optimize.tilt,permute_smul,permute_mul,permute_mul,face_fixed]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance
end
