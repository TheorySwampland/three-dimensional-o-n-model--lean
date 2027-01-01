module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Ordinary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Pass
import Mathlib.Tactic.Positivity

/-! Construct the signed point maps from the physical centered map.
Only the background source needs its spherical vacuum correction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Chamber

open Network Network.Flow
open Letter.Period.Magnetic (N)
open Mixed (Graph)
open Projection.Carrier (State)
open scoped Classical

variable {E G W U V J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup J] [NormedSpace ℝ J]
    {ε : ℝ}

variable (d : Projection.Signed.Data E)

local notation "full" => d.split 1 (by norm_num)
local notation "plus" => d.projection 1 (by norm_num)
local notation "minus" => d.projection (-1) (by norm_num)

set_option maxHeartbeats 900000

variable (v : N Graph) (D : State E (N Graph) →L[ℝ] State E (N Graph))
    (o : Projection.Section E W) (h : ε^2 = 1)

local notation "α" => (1:ℝ)
local notation "ω" => (-1:ℝ)
local notation "h₊" => (show (1:ℝ)^2 = 1 by norm_num)
local notation "h₋" => (show (-1:ℝ)^2 = 1 by norm_num)

def remove : State E (N Graph) →L[ℝ] State E (N Graph) :=
  1 - (d.value.comp Carrier.regular).smulRight ((d.unit,v),0)

def transfer := (split o h).pull.comp ((D.comp (remove d v)).comp (split o h).push)

theorem source_full (hv : Polarity.neg v = v) (x : State (d.whole 1) (sheet 1)) :
    embed h₊ (start (Carrier.ingress plus full) (d.value.comp (full).push)
      ((axis h₊).pull v) x) = remove d v ((split full h₊).push x) := by
  have hv' : (axis h₊).push ((axis h₊).pull v) = v :=
    (signed h₊).project h₊ (hv.trans (one_smul ℝ v).symm)
  change ((Carrier.ingress plus full x.1.1,
    (axis h₊).push (x.1.2 - d.value x.1.1.val • (axis h₊).pull v)),(axis h₊).push x.2) =
    ((x.1.1.val - d.value x.1.1.val • d.unit,(axis h₊).push x.1.2 - d.value x.1.1.val • v),
      (axis h₊).push x.2 - d.value x.1.1.val • (0:N Graph))
  rw [enter_full,map_sub,map_smul,hv',smul_zero,sub_zero]

theorem source_odd (x : State (d.space (-1)) (sheet (-1))) :
    embed h₋ (start (minus).push 0 0 x) = remove d v ((split minus h₋).push x) := by
  change ((x.1.1.val,(axis h₋).push (x.1.2 - (0:ℝ) • 0)),(axis h₋).push x.2) =
    ((x.1.1.val - d.value x.1.1.val • d.unit,(axis h₋).push x.1.2 - d.value x.1.1.val • v),
      (axis h₋).push x.2 - d.value x.1.1.val • (0:N Graph))
  simp only [clear_odd,zero_smul,sub_zero]

def rate (c : ℝ) := max 1 (max ‖Carrier.ingress plus full‖ (1+‖d.value.comp (full).push‖*c))

theorem rate_one (c : ℝ) : 1 ≤ rate d c := le_max_left ..

theorem price {c : ℝ} (hc : ‖v‖ ≤ c) :
    1+‖d.value.comp (full).push‖*‖(axis h₊).pull v‖ ≤ rate d c :=
  (add_le_add le_rfl (mul_le_mul_of_nonneg_left ((contract h₊ v).trans hc)
    (by positivity))).trans ((le_max_right ..).trans (le_max_right ..))

end Chamber

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
