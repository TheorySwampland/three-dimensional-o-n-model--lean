module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Draw.Action
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The non-point transfer is a pure reassignment. Its spare exponential
cost and the change in the support weight give uniform power decay. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid

open Finset Atlas Pressure.Geometry
open Spherical.Projection (Canvas)
open Acceleration.Scalar (Hull embed)
open scoped Classical
open Reference Translation.Vacuum Network.Flow
open Spherical.Projection.Registration (Model)
open Spherical.Projection.Carrier
open Cost (Stage)

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A}
    {κ E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {F : Frame κ} {M : Model F}
    {c D B p δ R Z H L C : ℝ} {k : ℕ}
    (x : Record (n*b) ha (Common E)) (y : Record n ha (Common E))
    (w : Stage M E U n b ha c D B)
    (a : Bool → Anchor (n*b))

set_option maxHeartbeats 530000
set_option synthInstance.maxHeartbeats 140000

namespace Terms

variable {w} (q : Terms w k p δ R Z H L C)

variable (m : Cost.Gauge (canvas (n*b) ha) (Common E) (Common E) k b p c D H)
    (he : x.Even m)

attribute [local irreducible] Geometry.source Cost.Stage.dispatch

open Real (exp)
open Spherical.Projection.Price (discount)
variable {i : Finset (Cell (n*b))} {γ : ℝ}

theorem assign_cost (hi : i ∈ active (n*b) A ha) (hm : 2 ≤ i.card) :
    ‖w.aloneOp i‖ ≤ D * ((b:ℝ)^M.exponent * exp (M.toll A * i.card) * 2) := by
  have hc := active_connected _ hi
  rw [Cost.Stage.aloneOp,dite_eq_left hc,
    ite_eq_right (show i.card ≠ 1 from by omega)]
  exact Cost.assign_fee w.width w.scale w.positive w.threshold w.room w.S _ w.anchor hc
    (w.cost _) le_rfl

include q in
theorem output_weight (hp : M.exponent + γ ≤ p)
    (hex : (b:ℝ)^(M.exponent+γ) * exp (-(1/8*(b:ℝ))) ≤ 1)
    (hi : i ∈ active (n*b) A ha) (hm : 2 ≤ i.card) :
    Spherical.Projection.Price.weight b p (4*k) (w.target {.inl i}).card * ((b:ℝ)^M.exponent * exp (M.toll A*i.card)) ≤
      exp δ * (b:ℝ)^(-γ) * Spherical.Projection.Price.weight b p (4*k) i.card := by
  have h := (Cost.alone_route w.positive w.anchor i).inside
  have hc := active_connected _ hi
  rw [← neg_mul] at hex
  refine discount (base w) q.power hp hex hm ?_ ?_
  · intro he
    have ht : 8*i.card ≤ b := by
      have h' : 8*(i.card:ℝ) ≤ b := by linarith only [he]
      exact_mod_cast h'
    rw [Cost.Stage.target,seat_small w.anchor w.positive hc.1 ht,card_singleton]
  have hh : ((w.target {.inl i}).card:ℝ) ≤ (i.image (Cell.parent w.positive)).card :=
    Nat.cast_le.mpr (card_le_card h)
  have hx := mul_le_mul_of_nonneg_left hh (show 0 ≤ 4*(k:ℝ)+2 by positivity)
  linarith only [q.grid.support i hc,hx,mul_nonneg (Nat.cast_nonneg (α := ℝ) k)
    (Nat.cast_nonneg (α := ℝ) i.card),Nat.cast_nonneg (α := ℝ) (w.target {.inl i}).card,
    Nat.cast_nonneg (α := ℝ) i.card]

include q in
theorem raw_price (hp : M.exponent + γ ≤ p)
    (hex : (b:ℝ)^(M.exponent+γ) * exp (-(1/8*(b:ℝ))) ≤ 1)
    (hi : i ∈ active (n*b) A ha) (hm : 2 ≤ i.card) :
    Spherical.Projection.Price.weight b p (4*k) (w.target {.inl i}).card * ‖w.aloneOp i‖ ≤
      2*D*exp δ*(b:ℝ)^(-γ) * Spherical.Projection.Price.weight b p (4*k) i.card := by
  have hd := zero_le_one.trans w.minimum
  refine (mul_le_mul_of_nonneg_left (assign_cost (w := w) hi hm)
    (Spherical.Projection.Carrier.positive (base w) p k _).le).trans ?_
  have hw := mul_le_mul_of_nonneg_left (q.output_weight hp hex hi hm)
    (mul_nonneg two_pos.le hd)
  convert hw using 1 <;> ring

include q in
theorem multi_operator (hp : M.exponent + γ ≤ p)
    (hex : (b:ℝ)^(M.exponent+γ) * exp (-(1/8*(b:ℝ))) ≤ 1)
    (htake : m.take i = 1) (hread : m.read i = 0)
    (hi : i ∈ active (n*b) A ha) (hm : 2 ≤ i.card) (z : Common E) :
    ‖operator w m i z‖ ≤ 2*D*exp δ*(b:ℝ)^(-γ)*‖z‖ := by
  have ht : centered m i z = (Spherical.Projection.Price.weight b p (4*k) i.card)⁻¹ • z := by
    rw [centered,scale,_root_.smul_apply,_root_.sub_apply,htake,hread,
      ContinuousLinearMap.smulRight_apply]
    simp
  rw [operator,_root_.smul_apply,ContinuousLinearMap.comp_apply,ht,map_smul]
  exact Spherical.Projection.Carrier.transport (base w) _ (w.aloneOp i) z
    (q.raw_price hp hex hi hm)

end Terms

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid
end
