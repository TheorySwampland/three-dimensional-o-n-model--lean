module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Local.Array
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Use a single summable envelope for the entire differentiable
perturbation. The first derivative obeys the same bound after a
spatial change of norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Local

open Finset Reference Atlas Pressure.Geometry
open Spherical.Projection (Canvas height rate)
open Real (exp)
open scoped Classical

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A} {ξ₀ τ r B R C : ℝ}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

local notation "V" => Body n ha W
local notation "X" => (Cell n → U)
local notation "read" => Record.coordinate (ha := ha) (G := W)
local notation "S" => active n A ha


variable {f : (Cell n → U) → Body n ha W}

def Pieces (f : (Cell n → U) → Body n ha W) : Prop :=
  ∀ i ∈ active n A ha,
    Separate (Record.coordinate i ∘ f) ∧ Depends i (Record.coordinate i ∘ f)

def Small (f : (Cell n → U) → Body n ha W) (ξ₀ r B : ℝ) : Prop :=
  ∀ i ∈ active n A ha, Controlled i (Record.coordinate i ∘ f) ξ₀ r B

namespace Small
variable (h : Summation ha ξ₀) (hn : 0 < n)

include h hn in
omit [NormedSpace ℝ U] in
theorem norm (hf : Small f (reduce (reduce ξ₀)) r B) (hb : 0 ≤ B)
    {x : Cell n → U} (hx : ‖x‖ ≤ r) : ‖f x‖ ≤ B :=
  h.body hn _ hb fun i hi =>
    (((hf i hi).relax (reduce_pos h.1) hb).relax h.1 hb) x hx

variable (p : Triple f) (hf : Pieces f)
include h hf

theorem low (hs : Small f (reduce (reduce ξ₀)) (r+R) B)
    (hr : 0 < R) (hb : 0 ≤ B) {x : Cell n → U} (hx : ‖x‖ ≤ r) {i : Finset (Cell n)}
    (hi : i ∈ S) : ‖((read) i).comp (p.D x)‖ ≤ reduce ξ₀ ^ i.card * (2*B/R) :=
  (hs i hi).step (hf i hi).1 (hf i hi).2 (p.after ((read) i)).first hr
    (reduce_pos h.1) hb x hx

include hn

theorem derivative (hs : Small f (reduce (reduce ξ₀)) (r+R) B)
    (hr : 0 < R) (hb : 0 ≤ B) {x : Cell n → U} (hx : ‖x‖ ≤ r) : ‖p.D x‖ ≤ 2*B/R := by
  refine h.linear hn _ (by positivity) fun i hi =>
    (hs.low h p hf hr hb hx hi).trans ?_
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (reduce_pos h.1).le (reduce_le h.1) _) (by positivity)

theorem location (hs : Small f (reduce (reduce ξ₀)) (r+R) B)
    (hr : 0 < R) (hb : 0 ≤ B) {x : Cell n → U} (hx : ‖x‖ ≤ r)
    {u : Cell n → ℝ} (hv : Valid ha u) (y : Cell n → U) :
    ‖(canvas n ha).change (fun _ => W) u (p.D x y)‖ ≤
      2*B/R * ‖Locality.weight u y‖ := by
  refine h.body hn _ (by positivity) fun i hi => ?_
  let L := ((read) i).comp (p.D x)
  have hd : Depends i L := (hf i hi).2.direction (p.after ((read) i)).first x
  rw [Record.coordinate,Canvas.change_apply,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (weighted hv hi L hd y).trans ((mul_le_mul_of_nonneg_right
    (hs.low h p hf hr hb hx hi) (by positivity)).trans_eq ?_)
  rw [reduce,div_pow]
  have := pow_pos (Real.exp_pos 1) i.card
  field_simp

end Small

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Local
end
