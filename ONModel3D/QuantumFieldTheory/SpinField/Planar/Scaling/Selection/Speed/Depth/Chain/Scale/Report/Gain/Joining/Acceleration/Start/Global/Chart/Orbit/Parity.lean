module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Orbit.Arrow

/-! Parity multiplies under disjoint union. Applying it twice to the untouched factor recovers that factor with no change of scalar. -/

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

open Pressure.Grid.Symmetry (sign_lift sign_raw)

theorem signed_bound (a θ : Wide) (R : Rows M n) (p : Y) (i : ℕ) (x : V) :
    ‖down a θ (signed R p i x)‖ ≤ ‖down a θ (R p i x)‖ := by
  rw [signed,map_smul,norm_smul,parity_norm,one_mul,down_spin]
  exact spin_bound _

theorem signed_entry (hs : ∀ j (x : V), T j x = parity x * T j x)
    (R : Rows M n) (p : Y) (j : ℕ) (x : V) :
    entry (signed R) T j x p = parity x * entry R T j x p := by
  rw [entry,entry,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [signed,map_smul,_root_.smul_apply,smul_eq_mul,spin,N.eval_push]
  refine congrArg (fun f => parity x * N.eval _ (R p i x) f) (Table.ext fun g => ?_)
  rw [N.pull_apply,id_eq]
  exact (hs _ g).symm

theorem signed_scalar (M : Model F) (r : ℝ) (x : Surface.Chart M n) :
    Pressure.Grid.Symmetry.sign M r (Seed.scalar M r x.val) = parity x • Seed.scalar M r x.val :=
  sign_raw M r _

theorem parity_cancel (x y z : V) (he : inventory z.val = inventory x.val + inventory y.val) :
    parity z * parity y = parity x := by
  rw [parity,parity,parity,polarity_join he,mul_assoc,polarity_square,mul_one]

theorem signed_local (u : Localized hθ hn r A hA R) :
    Localized hθ hn r A hA (signed R) where
  permute := by
    intro p i x y he
    rw [output_signed,output_signed,map_smul,map_smul,← sign_lift,← sign_lift,
      u.permute p i x y he,parity,parity,polarity_eq he]
  separate := by
    intro p i x y z S₀ T₀ hx hy ha he
    rw [output_signed,output_signed,map_smul,map_smul,← sign_lift,← sign_lift,
      u.separate p i x y z S₀ T₀ hx hy ha he,map_mul,signed_scalar,mul_smul_comm,
      smul_smul,parity_cancel x y z he,smul_mul_assoc]

theorem Arrow.with_sign (u : Arrow η B hθ hn r A hA T R)
    (hs : ∀ j (x : V), T j x = parity x * T j x) :
    Arrow η B hθ hn r A hA T (signed R) where
  tested := by
    intro p i f
    simp only [signed,map_smul,_root_.smul_apply,smul_eq_mul,spin,N.eval_push]
    exact (parity_measurable M n).mul (u.tested p i _)
  support := by
    intro p i x S hx f hf
    rw [signed,map_smul,_root_.smul_apply,spin,N.eval_push]
    refine smul_eq_zero_of_right _ (u.support p i x S hx _ fun y hy => ?_)
    rw [N.pull_apply,id_eq,hf y hy,mul_zero]
  bound := fun a hl hu i x S =>
    (sum_le_sum fun p _ => signed_bound a θ R p i x).trans (u.bound a hl hu i x S)
  localize := signed_local u.localize
  balance := by
    intro x j
    simp only [signed_entry hs,← mul_sum,u.balance x j]
    rw [mul_left_comm (parity x),mul_left_comm (parity x),← hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Orbit
end
