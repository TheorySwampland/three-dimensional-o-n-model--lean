module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Route.Letters

/-! The two signed systems share a physical microscopic map and reflection.
The truncated system also tracks every original detector and its spatial weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Route

open Atlas (Cell Resolution)
open Spherical.Projection (System)
open Reference.Intermediate (stop)
open scoped Classical

variable {N : ℕ} {a : Schedule} {P : Prefix a}
    {W : ℕ → Type} [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : Tower W N a.r P.C a.L} {Q : FieldLaw 2}
    {I : Type} [Fintype I] {χ : Resolution} {O : Atlas.Instrument χ I}
    (h : Micro F w (O.grid N) Q) (t : Reflection h) (J : F →L[ℝ] W 0)

set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 180000

def NeutralLift (C e : ℝ) : Prop :=
  ∃ (V : Fin (N+1) → Type) (_ : ∀ i, NormedAddCommGroup (V i))
    (_ : ∀ i, NormedSpace ℝ (V i)) (_ : ∀ i, CompleteSpace (V i))
    (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
    (G : System V (fun i => Cell (χ.width (N-i.val))) E (Fin (χ.count N)) C)
    (L : Lift h G J 1 1) (u : G.Action),
    Respects L u t ∧ G.Control (a.ρ^2) ∧ ‖G.J‖ * (‖1-(G.Q 0).comp G.J‖ * 2) ≤ e

def MagneticLift (m : ℕ) (C e α H τ : ℝ) (A : Fin (χ.count N) → F ≃L[ℝ] F)
    (T : Fin (χ.count N) → ∀ i, W i ≃L[ℝ] W i) : Prop :=
  ∃ (V : Fin (m+1) → Type) (_ : ∀ i, NormedAddCommGroup (V i))
    (_ : ∀ i, NormedSpace ℝ (V i)) (_ : ∀ i, CompleteSpace (V i))
    (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
    (G : System V (fun i => Cell (χ.width (N-i.val))) E (Fin (χ.count N)) C)
    (L : Lift h G J (-1) α) (u : G.Action),
    Respects L u t ∧ G.Control (a.ρ^2) ∧ ‖G.J‖ * (‖1-(G.Q 0).comp G.J‖ * 2) ≤ e ∧
    L.Weights A T ∧ ∃ l : Letters L u H τ, l.z = id

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Route
end
