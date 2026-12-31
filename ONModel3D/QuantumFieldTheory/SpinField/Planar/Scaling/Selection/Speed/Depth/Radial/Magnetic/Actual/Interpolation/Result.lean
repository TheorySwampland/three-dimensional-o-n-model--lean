module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interpolation.Trim
import Mathlib.Tactic.Ring

/-! The stationary equations use exactly the finite interpolation nodes
of the paired potential and signed-law update. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interpolation

open Filter Finset Module Reference Reference.Action Reference.Action.Series MvPowerSeries
open Reference.Substitution (mon)
open Axis (pull line line_zero terms mem_terms term_pull monomial_line)
open scoped Classical Topology

variable {n m k : ℕ} {E : Type} [AddCommGroup E] [Module ℝ E]


open Critical Meet.Reading Meet.Reading.Orbit
open Meet.Restart.Layer (unitTest average)
open Letter.Packet.Field (Model)
open Letter
open LocalTest (Predicts weight_box)
open Axis (State Test Potential Law Kernel)
open Posterior (ray ray_zero ray_term single_apply)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} (v : Model Q Δ m A)
    (T : Axis.Kernel v) (hT : ∀ x hx, Predicts (weight_box v.estimates x hx) cubes.box (T x))


open Update.Power (extract)

variable (H : Axis.Potential v) (h : ℕ → Axis.State v) (h₀ : term 0 H = 0)
    (hh : ∀ n, term (Finsupp.single () (n+1)) H = h n)
    (G : Axis.Law v) (g : ℕ → Dual ℝ (Axis.Test v)) (g₀ : term 0 G = average v.fixed)
    (hg : ∀ n, term (Finsupp.single () (n+1)) G = g n)

include hT h₀ hh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 950000 in
theorem forward (n : ℕ) :
    term (Finsupp.single () (n+1)) (Axis.advance v T H) =
      v.U.reduced v.homogeneous v.estimates (h n) +
      ∑ d ∈ range n, extract ((n+1)^2) (n+1) (fun t =>
        v.U.C v.estimates (((((d+1:ℕ):ℝ)+1)⁻¹) • response v T (curve h n t) (d+1)
          (Meet.Restart.Layer.block v.fixed v.homogeneous (v.U.I v.fixed (curve h n t))))) := by
  obtain ⟨S,hS,_⟩ := Letter.Packet.select (Fin (n+1)) v.estimates v.screen v.homogeneous
  have hu {a : Fin (n+1) → MvPowerSeries Unit ℝ} := motion_pull v T hT S hS (inputs h n) (inputs_zero h n) (a := a)
  rw [cut_forward v T hT H h h₀ hh n,← hu (fun _ => path_zero _),breakdown,
    hu (line_zero _),pull_top,first_forward v T hT]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  apply congrArg (extract _ _)
  funext t
  rw [hu (line_zero _),pull_lower,ray_forward v T hT _ (i+1)]

include g₀ hg in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 950000 in
theorem backward (n : ℕ) :
    term (Finsupp.single () (n+1)) (Axis.prior v T H G) =
      (g n).comp (response v T (h n) 0) +
        (average v.fixed).comp (response v T (h n) 1) +
      ∑ d ∈ range n, extract ((n+1)^2) (n+1) (fun t =>
        (curve g n t).comp (response v T (curve h n t) (d+1)) +
          (average v.fixed).comp (response v T (curve h n t) (d+2))) := by
  obtain ⟨S,hS,_⟩ := Letter.Packet.select (Fin (n+1)) v.estimates v.screen v.homogeneous
  have hu {a : Fin (n+1) → MvPowerSeries Unit ℝ} :=
    law_pull v T hT S hS (inputs h n) (inputs_zero h n)
      (inputs g n + embed (average v.fixed)) (a := a)
  rw [cut_backward v T hT H h h₀ hh G g g₀ hg n,← hu (fun _ => path_zero _),breakdown,
    hu (line_zero _),map_add,Axis.pull_embed (line_zero _),pull_top,pull_top,
    ray_backward v T _ _ 0]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  apply congrArg (extract _ _)
  funext t
  rw [hu (line_zero _),map_add,Axis.pull_embed (line_zero _),pull_lower,pull_lower,
    ray_backward v T _ _ (i+1)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interpolation
end
