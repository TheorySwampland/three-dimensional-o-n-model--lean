module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Mix.Curve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Mix.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Mix.Jet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Optimizer.Vector
import Mathlib.Tactic.Linarith

/-! One fixed-angle Gram comparison for the four paths. These
conditions involve only the original paths and their first derivatives
at the common center. They are independent of the scalar optimizer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip.Mix

open Complex Filter Set
open scoped Real Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

structure Frame (A : ClosedSubmodule ℝ H) (ξ : H) (N L : ℝ)
    (F P : ℝ → ℝ) (s c M δ : ℝ) where
  X : Fin 4 → ℂ → H
  V : Fin 4 → H
  jet : Jet δ
  center : X 0 0 = ξ
  norm : ‖X 0 0‖^2 = N
  admits : Endpoint A (X 0 0)
  bounded : ∀ i, Half.Bounded (X i)
  member : ∀ i, ∀ u : ℝ, X i u ∈ A
  derivative : ∀ i, HasDerivAt (fun u : ℝ => X i u) (V i) 0
  lead : L - δ * N ≤ (⟪X 0 0, V 0⟫_ℂ).im
  phase : |(⟪X 0 0, X 1 0⟫_ℂ).im - N| ≤ δ * N
  band : |(⟪X 0 0, X 3 0⟫_ℂ).im - N * P s| ≤ δ * N
  diameter : ∀ u : ℝ, ∀ w : Fin 4 → ℂ, (∀ i, (w i).im = 0) →
    ‖combine w (fun i => X i u)‖^2 ≤ N *
      (diameterNorm F s c (base u) * gram I (P (s + bottom c (base u))) M w +
        jet.error (base u) w + δ * base u ^ 2 * size w)
  arc : ∀ u : ℝ, ∀ w : Fin 4 → ℂ,
    ‖combine w (fun i => X i (u + π * I))‖^2 ≤ N *
      (arcNorm F s c (ratio u) * gram (-I) (P (s + top c (ratio u))) M w + δ * size w)

variable {A : ClosedSubmodule ℝ H} {ξ : H} {N L s c M δ ε : ℝ} {F P : ℝ → ℝ}

def Param.slopePrice (a : Param) := 1 + (|a.t * a.v.coeff 1| + |a.q.coeff 1|) / 4

theorem Frame.slope (h : Frame A ξ N L F P s c M δ) (a : Param) (hn : 0 < N)
    (he : δ * a.slopePrice ≤ ε) :
    L + N * ((a.t * a.v.coeff 1 * P s - a.q.coeff 1) / 4 - ε) ≤
      (⟪a.curve h.X 0, a.speed h.X h.V⟫_ℂ).im := by
  have hh := mul_le_mul_of_nonneg_left h.phase (abs_nonneg (a.q.coeff 1))
  have hb := mul_le_mul_of_nonneg_left h.band (abs_nonneg (a.t * a.v.coeff 1))
  rw [← abs_mul] at hh hb
  rw [a.imag]
  unfold Param.slopePrice at he
  linarith only [h.lead, (abs_le.mp hh).2, (abs_le.mp hb).1,
    mul_le_mul_of_nonneg_left he hn.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip.Mix
end
