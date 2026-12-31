module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interpolation.Ray
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis.Order
import Mathlib.Tactic.Ring

/-! Truncating the two input series strictly above the chosen degree
does not change the output at that degree. -/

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


variable (H : Axis.Potential v) (h : ℕ → Axis.State v) (h₀ : term 0 H = 0)
    (hh : ∀ n, term (Finsupp.single () (n+1)) H = h n)
    (G : Axis.Law v) (g : ℕ → Dual ℝ (Axis.Test v)) (g₀ : term 0 G = average v.fixed)
    (hg : ∀ n, term (Finsupp.single () (n+1)) G = g n)

include hT h₀ hh in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem cut_forward (n : ℕ) :
    term (Finsupp.single () (n+1)) (Axis.advance v T H) =
      term (Finsupp.single () (n+1)) (Axis.advance v T (pull (path n) (inputs h n))) := by
  have he := cut h h₀ hh n
  have hd : (Finsupp.single () (n+1)).degree = n+1 := Finsupp.degree_single ..
  have hx : term 0 (pull (path n) (inputs h n)) = 0 := (Axis.pull_initial ..).trans
    (inputs_zero ..)
  have hh' := Axis.forward_order (covers v T hT) h₀ hx (d := Finsupp.single () (n+1))
    (fun i hi => he _ (by omega))
  rw [he _ (by omega : (Finsupp.single () (n+1)).degree < n+2)] at hh'
  apply sub_eq_zero.mp
  refine hh'.trans ?_
  exact (congrArg (v.U.reduced v.homogeneous v.estimates) (sub_self _)).trans (map_zero _)

include g₀ hg in
theorem cut_law (n : ℕ) : Center.Same (n+2) G
    (pull (path n) (inputs g n + embed (average v.fixed))) := by
  let F := G - embed (average v.fixed)
  have hF : term 0 F = 0 := by unfold F; rw [map_sub,initial,g₀,sub_self]
  have hh' (j : ℕ) : term (Finsupp.single () (j+1)) F = g j := by
    unfold F
    rw [map_sub,term_embed,ite_eq_right (by simp),sub_zero,hg]
  have ht := (cut g hF hh' n).add
    (Center.same_refl (n+2) (embed (average v.fixed) : Axis.Law v))
  rw [map_add,Axis.pull_embed (fun _ => path_zero _)]
  unfold F at ht
  rwa [sub_add_cancel] at ht

include hT h₀ hh g₀ hg in
set_option maxRecDepth 4096 in
theorem cut_backward (n : ℕ) :
    term (Finsupp.single () (n+1)) (Axis.prior v T H G) =
      term (Finsupp.single () (n+1)) (Axis.prior v T (pull (path n) (inputs h n))
        (pull (path n) (inputs g n + embed (average v.fixed)))) := by
  have he := (cut h h₀ hh n).linear (v.U.I v.fixed)
  have hu := cut_law v G g g₀ hg n
  have hx : term 0 (pull (path n) (inputs h n)) = 0 := (Axis.pull_initial ..).trans
    (inputs_zero ..)
  have hh' := LocalTest.predicts (covers v T hT)
  rw [Axis.prior,Axis.prior,lift_term,lift_term]
  refine sum_congr rfl fun d hd => ?_
  have h₁ := congrArg Finsupp.degree (mem_antidiagonal.mp hd)
  rw [map_add,Finsupp.degree_single] at h₁
  rw [hu d.2 (by omega),hh'.causal _ _ (by rw [term_linear,h₀,map_zero])
    (by rw [term_linear,hx,map_zero]) d.1 (fun i hi => he i (by omega))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interpolation
end
