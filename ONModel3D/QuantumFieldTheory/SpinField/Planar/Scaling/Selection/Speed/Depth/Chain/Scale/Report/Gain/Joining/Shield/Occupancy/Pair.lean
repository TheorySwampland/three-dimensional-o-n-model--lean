module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Body
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Shrink.Carrier
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Reprice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Placement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Join the inverse record to the untouched letters, with one copy of the point price for every graph. The mask tests only the values already recorded. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Occupancy

open Finset Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Placement (price_stack)
open Acceleration.Support (Space Carrier Fiber)
open Acceleration.Start.Local (clip measurable_clip)
open Translation.Reversal.Monomial
  (Frozen frozen frozenPrice frozenPrice_pos join join_measurable join_carrier)
open scoped Classical

variable {κ Z : Type} {F : Frame κ}
    {V X W Y M : Finset Site} {u v r u₁ : ℝ} {η a χ : Wide}

set_option maxHeartbeats 1000000

namespace Entry

local notation "Front" => Label.State (Subtype fun i => i ∈ V) Z F u r X
local notation "Back" => Frozen F v r Y
local notation "Pair" => Front × Back

variable (p : ↥V → Z) (ha : η.val ≤ a.val) (hχ : η.val ≤ χ.val)

def matchesPin (p : ↥V → Z) (l : Label ↥V Z) := ∀ i ∈ l.seen, l.value i = p i

def factor (η a χ : Wide) (z : Pair) :=
  if matchesPin p z.1.1 then
    Slot.price F η.val (Translation.Reversal.Monomial.join z.1.2.val z.2) / (Slot.price F a.val z.1.2.val * frozenPrice χ z.2)
  else 0

theorem measurable_joined :
    Measurable (fun z : Pair => Translation.Reversal.Monomial.join z.1.2.val z.2) :=
  join_measurable.comp
    ((measurable_subtypeVal.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)

theorem measurable_factor (η a χ : Wide) :
    Measurable (factor (F := F) (Y := Y) (u := u) (v := v) (r := r) (X := X) p η a χ) := by
  have he : MeasurableSet {z : Pair | matchesPin p z.1.1} :=
    (measurable_fst.comp measurable_fst) (show MeasurableSet {l | matchesPin p l} from trivial)
  refine Measurable.ite he
    (((Slot.measurable_price F η.val).comp measurable_joined).div ?_) measurable_const
  refine ((Slot.measurable_price F a.val).comp
    (measurable_subtypeVal.comp (measurable_snd.comp measurable_fst))).mul ?_
  exact Finset.measurable_fun_prod _ fun i _ =>
    (Slot.measurable_price F χ.val).comp
      (measurable_subtypeVal.comp ((measurable_pi_apply i).comp measurable_snd))

theorem one_charge (F : Frame κ) (η : Wide) (x y : Flow.Family) :
    Slot.price F η.val (Flow.join x y) * Real.exp η.val ≤ Slot.price F η.val x * Slot.price F η.val y := by
  have hs : Slot.size F (Flow.join x y) + 1 ≤ Slot.size F x + Slot.size F y := by
    have hg := mul_le_mul_of_nonneg_left (Slot.gaps_join x y 2) (gapRate_pos F.ratio.val).le
    rw [Slot.size,Slot.size,Slot.size,Flow.count_join,
      show ((Flow.join x y).1:ℝ) = (x.1:ℝ) + y.1 from Nat.cast_add _ _]
    push_cast
    linarith only [hg]
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs η.nonneg)
  rw [mul_add,mul_one,mul_add,Real.exp_add,Real.exp_add] at he
  rw [Slot.price,Slot.price,Slot.price,Flow.count_join,
    show (Flow.join x y).1 = x.1 + y.1 from rfl,pow_add,pow_add,mul_assoc _ (Real.exp _) (Real.exp _)]
  have hC := F.cost_pos
  have hB := markPrice_pos F.ratio.property
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring)

theorem joint_price (η : Wide) (x : Flow.Family) (y : Back) :
    Slot.price F η.val (Translation.Reversal.Monomial.join x y) ≤ Slot.price F η.val x * frozenPrice η y := by
  refine le_of_mul_le_mul_right ?_ (Real.exp_pos η.val)
  refine (one_charge F η x _).trans ?_
  rw [mul_assoc,mul_comm (frozenPrice η y)]
  exact mul_le_mul_of_nonneg_left (price_stack F η.nonneg _) (Slot.price_pos ..).le

include ha hχ in
theorem factor_bound (z : Pair) : |factor p η a χ z| ≤ 1 := by
  rw [factor]
  split
  · have hh := mul_pos (Slot.price_pos F a.val z.1.2.val) (frozenPrice_pos χ z.2)
    rw [abs_of_pos (div_pos (Slot.price_pos ..) hh),div_le_one hh]
    refine (joint_price η _ _).trans (mul_le_mul
      (Scaling.Selection.Letter.Period.Magnetic.Recovery.price_le ha _) ?_
      (frozenPrice_pos ..).le (Slot.price_pos ..).le)
    exact prod_le_prod₀ (fun _ _ => (Slot.price_pos ..).le)
      (fun _ _ => Scaling.Selection.Letter.Period.Magnetic.Recovery.price_le hχ _)
  rw [abs_zero]
  exact zero_le_one

end Entry

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Occupancy
end
