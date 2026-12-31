module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Locality
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Response
import Mathlib.Tactic.Positivity

/-! One bounded controller acts on the normalized magnetic targets.
Its evaluation on any solution of the reference equation satisfies
the terminal and range conditions of the perturbed chain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure

open Reference Reference.Tuning Filter Finset Real
open scoped Topology Classical

open Boundary
open Response (Normalized)
open Locality (conjugate reweight)

variable {m : ℕ} {V E : Fin (m+1) → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)] [∀ i, CompleteSpace (V i)]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    {D : Chain ℝ V E} {ρ C δ : ℝ}
    {J : E 0 →L[ℝ] V 0} {L : ∀ j : Fin m, V j.castSucc →L[ℝ] V j.succ}

structure Odd (D : Chain ℝ V E) (J : E 0 →L[ℝ] V 0)
    (L : ∀ j : Fin m, V j.castSucc →L[ℝ] V j.succ) (ρ C δ : ℝ) : Prop where
  stable : Stable D ρ C
  nonneg : 0 ≤ δ
  small : budget C * δ ≤ 1/2
  input : ‖J - D.B 0‖ ≤ δ
  step : ∀ j, ‖L j - D.A j‖ ≤ ‖ρ‖ ^ j.succ.val * δ

structure Controller (D : Chain ℝ V E) (J : E 0 →L[ℝ] V 0)
    (L : ∀ j : Fin m, V j.castSucc →L[ℝ] V j.succ) (ρ C δ : ℝ) where
  b : (∀ i, V i) →L[ℝ] E 0
  w : (∀ i, V i) →ₗ[ℝ] (∀ i, V i)
  bound : ‖b‖ ≤ Response.price C δ
  cost : ∀ y i, ‖w y i‖ ≤ ‖ρ‖ ^ i.val * (Response.price C δ * ‖y‖)
  solution : ∀ y, (∀ j : Fin m, y j.succ = D.A j (y j.castSucc)) → Normalized D J L y (b y) (w y)

omit [∀ i, CompleteSpace (V i)] [∀ i, CompleteSpace (E i)] in
theorem Odd.price (h : Odd D J L ρ C δ) : 0 ≤ Response.price C δ := by
  have := h.stable.budget_nonneg
  unfold Response.price
  positivity

theorem Odd.controller (h : Odd D J L ρ C δ) : Nonempty (Controller D J L ρ C δ) := by
  obtain ⟨b,w,hs⟩ := Response.linear h.stable h.nonneg h.small h.input h.step
  let B := b.mkContinuous (Response.price C δ) (fun y => (hs y).1)
  exact ⟨B,w,B.opNorm_le_bound h.price (fun y => (hs y).1),
    fun y => (hs y).2.1,fun y => (hs y).2.2⟩

structure Spatial (D : Chain ℝ V E) (J : E 0 →L[ℝ] V 0)
    (L : ∀ j : Fin m, V j.castSucc →L[ℝ] V j.succ) (ρ C δ : ℝ)
    (P : ∀ i, V i ≃L[ℝ] V i) (Q : ∀ i, E i ≃L[ℝ] E i) : Prop where
  stable : Stable (reweight P Q D) ρ C
  input : ‖conjugate (Q 0) (P 0) (J - D.B 0)‖ ≤ δ
  step : ∀ j, ‖conjugate (P j.castSucc) (P j.succ) (L j - D.A j)‖ ≤ ‖ρ‖ ^ j.succ.val * δ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end
