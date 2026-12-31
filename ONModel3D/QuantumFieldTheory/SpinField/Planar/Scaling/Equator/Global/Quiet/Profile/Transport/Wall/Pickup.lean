module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Wall.Weighted

/-! Contracting the raw velocities with the marked probes against
the exterior wall gives precisely the selected translation terms.
The same geometric coefficients act on both score sums. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian MeasureTheory StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Posterior Mesh
open Mesh.Height
open Chain.Detector (joint)
open Response.Probe (Sample Bounds normal)
open Equator.Trace.Source.Local.Report (mark mark_square markCost noise_eq noiseCost)
open Selection.Observation.Estimate.Ward
open scoped Classical

variable {I : Type} [Fintype I] {ν : Grid.Law} {r : ℕ} {X : Observable}
    {T : Grid.Table I} {A : Finset Site} {L h a B : ℝ}
    {V : I → Chain.Label → Fin 2 → Observable} {n : ℕ}

open Detector (picked position position_eq factor)
open Response.Probe (FiniteMoment)

theorem raw_sum (ht : FiniteMoment ν T) (hx : WallTest r X)
    (J : Chain.Jet) (e : Fin n ↪ I × Fin 2) (c : ℝ) :
    (∑ k, ∫ σ, picked T J e k σ * X σ ∂ν.toMeasure) =
      ∑ i, ∑ b, factor T J i b *
        ∫ p, rawScore T.signal T.velocity i b p * mark T e c p * X p.1
          ∂(joint ν I).toMeasure := by
  have h₀ : WallTest 1 (fun _ => 1) :=
    ⟨measurable_const,fun _ _ _ => rfl,fun _ => le_of_eq (abs_one)⟩
  have h₁ := weighted_finite ht hx
  have h₂ := (position_eq h₁ J e c).2.symm.trans
    (by simpa only [mul_one] using position_sum h₁ h₀ J e c)
  simp only [weighted_picked,weighted_score ht hx] at h₂ ⊢
  exact h₂

theorem wall_difference (ht : FiniteMoment ν T) (hx : WallTest r X)
    (J : Chain.Jet) (e : Fin n ↪ I × Fin 2) (c : ℝ) :
    (∑ k, ∫ σ, picked T J e k σ * X σ ∂ν.toMeasure) -
      (∫ p, position T J ν e c p * X p.1 ∂(joint ν I).toMeasure) =
      ∑ i, ∑ b, factor T J i b *
        ((∫ p, rawScore T.signal T.velocity i b p * mark T e c p * X p.1
          ∂(joint ν I).toMeasure) -
        ∫ p, sampledScore ν T.signal T.velocity i b p * mark T e c p * X p.1
          ∂(joint ν I).toMeasure) := by
  rw [raw_sum ht hx J e c,position_sum ht hx]
  simp only [mul_sub,Finset.sum_sub_distrib]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
