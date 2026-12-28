module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Adapt
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Origin
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! The same mesh is used in the two auxiliary comparisons and in
the variable-height experiment. No choice depending on a realized
spin or on the sampled height is needed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Origin

open MeasureTheory Finset StatisticalMechanics Filter
open Budget.Plan (Grid)
open Budget.Plan.Scale (sigma step epsilon)
open Budget.Plan.Pulse (allowance order)
open Critical NonGaussian
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube)

variable {ν : Channel.State} (o : Origin ν)

theorem designs (h : o.a.finite ν o.C o.d o.l)
    (hr : ∀ U : ℝ, 1 ≤ U → o.a.shell ν o.C U o.d.α) :
    Designs ν o.d o.l (o.d.α / 2) := by
  have ht := Current.bounded_twist
  have hν := o.growth.free
  have hp := Budget.Plan.probes o.calibration ht o.finiteCover o.positive.le o.old
    o.growth o.a o.mesh o.fine o.depth o.wide o.l (o.transits _) h
  obtain ⟨q,hq⟩ := draws ht o.growth o.a o.mesh o.fine (o.l*o.d.p+1) 4 o.transits
  intro n _ M hM δ hδ
  let K := max (allowance o.C (order (sigma o.α (step o.J)))) (24*M*o.C^2)
  obtain ⟨z,hz⟩ := eventually_atTop.mp (Grid.eventually_mark o.growth.pos o.C K o.J)
  have he := replacement hν hM (hr _ (le_max_left ..))
  have hκ := half_pos o.d.pos
  have hk : 8*(o.d.α/2) ≤ epsilon o.α := by
    linarith only [Grid.magnetic_exponent o.narrow,o.d.pos]
  refine ⟨4,q,2,max 2 (2048 * o.d.C^2),zero_le_two,le_max_right ..,?_⟩
  filter_upwards [hp,he,hq hδ,range_eventually o.power hM hδ,eventually_ge_atTop z,
    (tendsto_rpow_atTop hκ).eventually_ge_atTop 2] with m h₁ h₂ h₃ h₄ hm hu
  filter_upwards [h₃,eventually_ge_atTop 1] with B hd hb
  intro g
  refine ⟨h₁ g hb h₄,fun i u hv => ?_⟩
  obtain ⟨w⟩ := hd g i
  obtain ⟨hn,hb',hc⟩ := hz _ (hm.trans w.selected_ratio)
  have hs := h₂ w hb
  rw [show o.d.α = 2 * (o.d.α / 2) by linarith] at hs
  exact ⟨w.t.Ω w.U,inferInstance,⟨w.mark hν hb (zero_lt_one.trans_le hM) h₄.one hv hn
    (le_max_left ..) (le_max_right ..) hk hb' hc hκ hu (le_max_left ..) hs⟩⟩

theorem average (h : o.a.finite ν o.C o.d o.l)
    (hr : ∀ U : ℝ, 1 ≤ U → o.a.shell ν o.C U o.d.α) : Average ν :=
  (o.designs h hr).average o.calibration o.base o.power (half_pos o.d.pos)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Origin
