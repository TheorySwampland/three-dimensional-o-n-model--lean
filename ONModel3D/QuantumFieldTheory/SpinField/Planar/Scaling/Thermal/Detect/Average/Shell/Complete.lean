module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Complete
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Plan.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Precision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Design
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Bill
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Make
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Magnetic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! The same mesh is used in the two auxiliary comparisons and in the
variable-height experiment, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell.Origin

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Shell Scaling.Equator.Window.Ramp.Shell.Origin

open MeasureTheory Finset StatisticalMechanics Filter
open Critical NonGaussian
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube)

variable (o : Origin)

theorem designs (ht : Current.BoundedTwist) (h : Budget.Plan.Reserve.finite o.a o.C o.d o.l)
    (hr : ∀ U : ℝ, 1 ≤ U → Budget.Plan.Reserve.shell o.a o.C U o.d.α) :
    Designs o.d o.l (o.d.α / 2) := by
  have hp := Budget.Plan.probes o.calibration ht o.finiteCover o.positive.le o.old
    o.growth o.a o.mesh o.fine o.depth o.wide o.l h
  obtain ⟨q,hq⟩ := draws ht o.growth o.a o.mesh o.fine (o.l*o.d.p+1) 4
  intro n _ M hM δ hδ
  let K := max (Budget.Plan.Pulse.allowance o.C (Budget.Plan.Pulse.order (Budget.Plan.Scale.sigma o.α (Budget.Plan.Scale.step o.J)))) (24*M*o.C^2)
  obtain ⟨z,hz⟩ := eventually_atTop.mp (Budget.Plan.Grid.eventually_mark o.growth.pos o.C K o.J)
  have he := replacement ht hM (hr _ (le_max_left ..))
  have hκ := half_pos o.d.pos
  have hk : 8*(o.d.α/2) ≤ Budget.Plan.Scale.epsilon o.α := by
    linarith only [Budget.Plan.Grid.magnetic_exponent o.narrow,o.d.pos]
  refine ⟨4,q,2,max 2 (2048 * o.d.C^2),zero_le_two,le_max_right ..,?_⟩
  filter_upwards [hp,he,hq hδ,range_eventually o.power hM hδ,eventually_ge_atTop z,
    (tendsto_rpow_atTop hκ).eventually_ge_atTop 2] with m h₁ h₂ h₃ h₄ hm hu
  filter_upwards [h₃,eventually_ge_atTop 1] with B hd hb
  intro β ν _ hν hmass g
  have hR := Problem.row_bound g hν hmass
  refine ⟨h₁ β ν hν g hb hR h₄,fun i u hv => ?_⟩
  obtain ⟨w⟩ := hd β ν hν g i hR
  obtain ⟨hn,hb',hc⟩ := hz _ (hm.trans w.selected_ratio)
  have hs := h₂ β ν w hb
  rw [show o.d.α = 2 * (o.d.α / 2) by linarith] at hs
  exact ⟨w.t.Ω w.U,inferInstance,⟨w.mark hν hb (zero_lt_one.trans_le hM) h₄.one hv hn
    (le_max_left ..) (le_max_right ..) hk hb' hc hκ hu (le_max_left ..) hs⟩⟩

theorem average (ht : Current.BoundedTwist) (h : Budget.Plan.Reserve.finite o.a o.C o.d o.l)
    (hr : ∀ U : ℝ, 1 ≤ U → Budget.Plan.Reserve.shell o.a o.C U o.d.α) :
    Detect.Mesh.Root.Block.ShellAverage :=
  (o.designs ht h hr).average o.calibration o.base o.power (half_pos o.d.pos)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell.Origin
end
