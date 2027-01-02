module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Orbit.Reflect

/-! On each finite set the reflected insertion has the original area cost. Its evaluated sum is reindexed by the same involution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Orbit

open Network Network.Flow
open Filter MeasureTheory Finset
open Letter.Period.Magnetic (N)
open Spherical Spherical.Projection
open Spherical.Atlas (Cell)
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Spherical.Pressure.Convolution.Raw.Surface (erase)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open scoped Classical Topology

variable {κ I Z : Type} {F : Frame κ} {M : Model F} {n : ℕ}
    {η θ a b : Wide} {B : ℝ}
local notation "Y" => Cell n
local notation "V" => Surface.Chart M n
local notation "W" => Surface.State I Z M n
local notation "D" => 1/(n:ℝ)
local notation "U" => Surface.State (Cell n) Unit M n
set_option maxHeartbeats 1600000

open Pressure.Convolution (inventory lift)
open Pressure.Grid.Reading (step_pos)
open Mark (negative)
open Mark.Orbit (polarity)
open Polarity (neg)
open Reflected (reflect)

open Pressure.Grid.Symmetry (polarity_eq polarity_join polarity_square)
open Pressure.Convolution (reversal reversal_project reversal_lift)
open Pressure.Grid.Orbit (mirror mirror_twice mirror_card)
variable {r A : ℝ} {hA : 0 ≤ A} {hn : 0 < n} {hθ : M.loss ≤ θ.val}
    {R S : Rows M n} {T : ℕ → Table.Map (Surface.Chart M n)}

theorem mirror_sum (s : Finset Y) (f : Y → ℝ) :
    ∑ p ∈ s, f p.mirror = ∑ p ∈ mirror s, f p := by
  rw [mirror,sum_image (Function.Involutive.injective Cell.mirror_mirror).injOn]

theorem mirrored_bound (u : Paid η θ B R) : Paid η θ B (mirrored R) := by
  intro a hl hu i x S₀
  have hb := u a hl hu i (reverse x) (mirror S₀)
  rw [← mirror_sum,mirror_card,reverse_price,reverse_size] at hb
  refine (sum_le_sum fun p _ => ?_).trans hb
  rw [mirrored,down_turn]
  exact turn_bound _

theorem mirrored_entry (ht : ∀ j (x y : V), x.val.mirror = y.val → T j x = T j y)
    (R : Rows M n) (p : Y) (j : ℕ) (x : V) :
    entry (mirrored R) T j x p = entry R T j (reverse x) p.mirror := by
  refine sum_congr rfl fun i _ => ?_
  rw [mirrored,turn,N.eval_reindex]
  refine congrArg (N.eval _ _) (Table.ext fun g => ?_)
  rw [N.pre_apply]
  exact (ht _ g (reverse g) rfl).symm

theorem Arrow.with_mirror (u : Arrow η B hθ hn r A hA T R)
    (ht : ∀ j (x y : V), x.val.mirror = y.val → T j x = T j y) :
    Arrow η B hθ hn r A hA T (mirrored R) where
  tested := by
    intro p i f
    simp only [mirrored,turn,N.eval_reindex]
    exact (u.tested p.mirror i _).comp (reverse_measurable M n)
  support := by
    intro p i x S hx f hf
    rw [mirrored,turn,N.eval_reindex]
    refine u.support p.mirror i (reverse x) (mirror S) (reverse_valid hx) _
      fun y hy => ?_
    rw [N.pre_apply]
    exact hf (reverse y) (reverse_insert hy)
  bound := mirrored_bound u.bound
  localize := mirrored_local u.localize
  balance := by
    intro x j
    simp only [mirrored_entry ht]
    rw [mirror_sum _ (entry R T j (reverse x)),mirror_all,u.balance,reverse_price,
      ← ht _ x (reverse x) rfl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Orbit
end
