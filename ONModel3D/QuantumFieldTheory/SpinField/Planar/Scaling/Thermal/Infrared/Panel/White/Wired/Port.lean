module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Port.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Port.Normalize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Depletion.Outer
import Mathlib.Tactic.Positivity

/-! Control the complete first entry at the measured row. The ordinary
component and the return via the outer root share the same tile. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open NonGaussian.Bridge (freeGraph response response_comm)
open Thermal.Ring (identify)
open Thermal.Ring.Patch (oneRoot fixed)
open Thermal.Length Thermal.Length.Weak
open Thermal.Length.Arrival (place place_eq)
open Critical Filter
open Current.Twist.Row.Jump (mean)
open NonGaussian.Bridge.Chain.Signed (environment)
open NonGaussian.Bridge (response_nonneg)
open Equator.Window.Ramp.Budget.Trial.Wired.Port (attach mem_inner sample_near)
open Equator.Window.Ramp.Budget.Trial.Wired (prune)
open Thermal.Length.Weak (fixed_nonneg)


theorem port (ht : Current.BoundedTwist) :
    ∃ K : ℝ, 0 < K ∧ Port K := by
  obtain ⟨B,hB,h⟩ := Port.ordinary_root ht
  obtain ⟨H,hH,f⟩ := Depletion.outer ht
  have hc := pointDecayConstant_pos
  refine ⟨343 * Real.sqrt pointDecayConstant * (B+16*H),by positivity,?_⟩
  intro β s d hs hd _
  have hd' : 8*s ≤ d := by omega
  filter_upwards [h β s d hs hd', f β s (d+1) hs (by omega), eventually_ge_atTop d] with N hN hf hvol
  intro q hq hu hv u hx he
  obtain ⟨x,_,rfl⟩ := mem_image.mp hx
  have hx' := Port.entrance β hs hd' he
  have ho : none ∉ Equator.Window.Ramp.Budget.Trial.Wired.Pair.inner s N := by simp [Equator.Window.Ramp.Budget.Trial.Wired.Pair.inner]
  have hxs : some x ∉ Equator.Window.Ramp.Budget.Trial.Wired.Pair.inner s N :=
    fun h' => hx' (Cut.box_subset (by omega : s ≤ 4*s) (mem_inner.mp h'))
  let D := environment (graph β d N) q
  have hp := prune D none _ ho _ hxs (Option.some_ne_none x)
  have hi := hN q hq hu hv x hx hx'
  have hr := hf q ⟨hq,hu,fun i hi => hv _ (mem_inner.mpr
    (Cut.box_subset (by omega : 4*s ≤ 8*s) hi))⟩
  have hj := attach D (box (3*s)) (Thermal.Length.Weak.sample N) (some x) none
    (show 0 ≤ Wire.weight β s from Real.sqrt_nonneg _) hH.le hp hi hr
  have heq : mean (graph β d N) q (Thermal.Length.Weak.sample N) (box (3*s)) (some x) =
      (∑ z ∈ box (3*s), response D 1 (some x) (Thermal.Length.Weak.sample N z)) / (box (3*s)).card := by
    unfold mean
    refine congrArg (· / ((box (3*s)).card:ℝ)) (sum_congr rfl fun y hy => ?_)
    have hl : q (Thermal.Length.Weak.sample N y) = 1 := hv _ (sample_near (hd'.trans hvol) hy)
    rw [Equator.Window.Ramp.Budget.Trial.Wired.Depletion.response_scale,hv _ hx,hl,Real.sqrt_one,one_mul,one_mul]
  rw [heq]
  exact Port.normalize β hs (fixed_nonneg ..) hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired
