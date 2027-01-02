module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Route.Solve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual.Channel.Result
import Mathlib.Tactic.Linarith

/-! Fix the neutral vector using the common response margin and the
actual differential error before the source direction is chosen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Route

open Reference Reference.Tuning Reference.Boundary Reference.Locality
open Spherical.Projection (System)
open Filter
open Reference.Intermediate (stop)
open scoped Topology Classical

variable {N : ℕ} {a : Schedule} {P : Prefix a}
    {W : ℕ → Type} [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : Tower W N a.r P.C a.L}
    {I : Type} [Fintype I] {χ : Atlas.Resolution} {O : Atlas.Instrument χ I}
    {Q : FieldLaw 2} {h : Micro F w (O.grid N) Q}
    {C K s δ e d α ε : ℝ}
    {J : F →L[ℝ] W 0} {b : F} {B : ∀ i, W i}

set_option maxHeartbeats 540000
set_option synthInstance.maxHeartbeats 140000

variable {t : Reflection h} {H M τ : ℝ} {p : Seminorm ℝ (SpinTest 2)}
    {A : Fin (χ.count N) → F ≃L[ℝ] F} {T : Fin (χ.count N) → ∀ i, W i ≃L[ℝ] W i}

theorem submargin (m : Response.Margin C K a.r (a.ρ^2) s δ e)
    (hK : P.C ≤ K) : Response.Margin C P.C a.r (a.ρ^2) s δ e :=
  {m with
    input := (add_le_add (mul_le_mul_of_nonneg_right hK m.radius.le) le_rfl).trans m.input
    layer := (mul_le_mul_of_nonneg_right hK m.radius.le).trans m.layer}

theorem background
    (q : NeutralLift h t J C (e/2))
    (m : Response.Margin C K a.r (a.ρ^2) s δ e)
    (hK : P.C ≤ K) (hs : s ≤ P.C) (hu : P.C*s ≤ 1)
    (h₀ : ‖h.U 0‖ ≤ e) (he : ‖h.D 0-J‖ ≤ e/2) :
    ∃ b B, Base h t b B s := by
  obtain ⟨V,_,_,_,E,_,_,_,G,L,u,r,c,j⟩ := q
  refine L.solved u h₀ ?_ r c (submargin m hK) hs hu
  exact (add_le_add he j).trans_eq (add_halves _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Route
end
