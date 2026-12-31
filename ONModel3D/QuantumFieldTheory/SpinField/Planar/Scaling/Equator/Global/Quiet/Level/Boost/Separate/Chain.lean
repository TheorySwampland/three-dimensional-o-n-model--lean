module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Separate.Exponential
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Word.Trace
import Mathlib.Tactic.Positivity

/-! A finite clipped angular path with a comparison to a fixed continuous orbit at its initial endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Separate

open Critical Filter MeasureTheory Real
open Recovery.Plane (space project vacuum)
open UniqueCFT.Modular
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q : FieldLaw 2} {j : space Q →ₗᵢ[ℂ] H} {M : VonNeumannAlgebra H}
    {c a : ℝ} {X : Field 2 → ℝ}

def Chain (M : VonNeumannAlgebra H) (j : space Q →ₗᵢ[ℂ] H)
    (U : ℝ → H →ₗᵢ[ℂ] H) (ζ : ℝ → H) (B c L : ℝ) (n : ℕ) : Prop :=
  let δ := π / (n:ℝ)
  ∃ (V : ℕ → Field 2 → ℝ) (η : ℕ → H)
    (hV : ∀ i ≤ n, TraceAction M j ((1+π)*L) (V i)),
    (∀ i < n, TraceAction M j (δ*L) (fun w => V (i+1) w - V i w)) ∧
    η 0 = ζ 0 ∧
    (∀ i (hi : i < n), Reach (fun t => U t)
      (((hV i hi.le).exponential (a := δ) (by unfold δ; positivity)).op (η i))
      (η (i+1)) δ) ∧
    ‖η n‖ ≤ B * exp (-c*L^2) ∧
    ∀ i, 0 < i → i ≤ n → ‖η i - ζ (i*δ)‖ ≤ B*(exp (i*δ*(1+π)*L) - 1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Separate
end
