module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Plate.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Slot.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Passage.Bridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A scalar translation Ward identity identifies the full strong
reading of the stress shell, including the direction of the shift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn

open Filter MeasureTheory QFTInfra.Foundation
open Stress.Fixed renaming Observable → Probe
open Stress.Fixed (IsBoundedObservable)
open Wall.Separation.Patch.Analytic.Parallel.Experiment (Annular localAction)
open Selection.Network.Eliminate.Origin.Cap
open Selection.Threshold (Fiber)
open Equator.Rigid.Special.Radial
open Equator.Peak.Wall.Width (Reading)
open UniqueCFT.Geometry.Wedge (Motion)
open Delete.Exterior (radius_limit)
open scoped InnerProductSpace Classical Topology

namespace Flux

variable {U : Ultrafilter ℕ} {P : Fiber} [CompleteSpace P.E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {E : Forecast.Experiment U P H} {T : Fin 3 → ℕ → Probe} {s R L : ℝ}
    {f : Point 2 → ℝ} {V : ℝ → Motion H} {x y : H}

def TimeLaw (E : Forecast.Experiment U P H) (R : ℝ) (f : Point 2 → ℝ) :=
  ∀ z : H, HasDerivAt (fun u => E.mixed (R/2) ![] ![] (E.p (R/2-u) z))
    (Traction.Flux.charge (E.response R ![] ![] z) (fun _ => QFTInfra.CFT.axis 2) f) 0

theorem Session.derivative (h : Session E s R T) (hf : Annular s L f)
    (ht : ∀ᶠ i in U, ∀ j, IsBoundedObservable (T j i))
    (hc : Clock V E.p) (hw : TimeLaw E R f)
    (hx : Reading E.C E.N E.j E.X (R/2) x)
    (hy : Reading E.C E.N E.j (localAction E.N 1 T E.X s f) R y) :
    HasDerivAt (fun u => E.p (R/2-u) x) y 0 := by
  have hR : 0 < R := by linarith only [h.positive,h.far]
  have h₀ : 256*E.b < R/2 := by linarith only [h.far,h.positive,h.small]
  have hd : DifferentiableAt ℝ (fun u => E.p (R/2-u) x) 0 := by
    have he := Passage.heat_derivative hc (half_pos hR) x
    have hh : DifferentiableAt ℝ (fun a => E.p a x) (R/2-(0:ℝ)) := by
      rw [sub_zero]
      exact he.differentiableAt
    exact hh.comp 0 (differentiableAt_const (R/2) |>.sub differentiableAt_id)
  let : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  refine hd.hasDerivAt.congr_deriv (ext_inner_right ℝ fun z => ?_)
  have ha := hd.hasDerivAt.inner ℝ (hasDerivAt_const (0:ℝ) z)
  rw [inner_zero_right,zero_add] at ha
  have hb := (hw z).congr_of_eventuallyEq (f₁ := fun u => ⟪E.p (R/2-u) x,z⟫_ℝ) (by
    filter_upwards [gt_mem_nhds (half_pos hR)] with u hu
    rw [E.empty h₀ _ _ hx,E.heats.symmetric _ (sub_nonneg.mpr hu.le)]
    rfl)
  exact (ha.unique hb).trans (tendsto_nhds_unique (h.shell_limit hf ht z)
    (Forecast.test_limit hy (radius_limit E.planes.top hR) z))

end Flux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn
end
