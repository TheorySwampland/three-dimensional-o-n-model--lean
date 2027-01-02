module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Occupancy.Pair

/-! The inverse measure and the physical tensor of the untouched letters occupy the same initial slot. A point test restores the entire price of their joined graph. -/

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

def attach (u₁ : ℝ) (M : Finset Site) : N (Pair) →L[ℝ] Space F u₁ r M :=
  N.push (fun z : Pair => clip F u₁ r M (Translation.Reversal.Monomial.join z.1.2.val z.2)) (factor p η a χ)
    ((measurable_clip ..).comp measurable_joined)
    (measurable_factor ..) zero_le_one (factor_bound p ha hχ)

def test (f : Table.Map (Fiber F u₁ r M)) : Table.Map (Pair) :=
  N.pull (fun z : Pair => clip F u₁ r M (Translation.Reversal.Monomial.join z.1.2.val z.2)) (factor p η a χ)
    ((measurable_clip ..).comp measurable_joined)
    (measurable_factor ..) zero_le_one (factor_bound p ha hχ) f

theorem price_test (x : Front) (y : Back) (f : Table.Map (Fiber F u₁ r M)) :
    Slot.price F a.val x.2.val * (frozenPrice χ y * test p ha hχ f (x,y)) =
      if matchesPin p x.1 then
        Slot.price F η.val (Translation.Reversal.Monomial.join x.2.val y) * f (clip F u₁ r M (Translation.Reversal.Monomial.join x.2.val y))
      else 0 := by
  rw [test,N.pull_apply,factor]
  by_cases h : matchesPin p x.1
  · rw [ite_eq_left h,ite_eq_left h,← mul_assoc,← mul_assoc,mul_div_cancel₀ _
      (mul_pos (Slot.price_pos ..) (frozenPrice_pos ..)).ne']
  rw [ite_eq_right h,ite_eq_right h,zero_mul,mul_zero,mul_zero]

def packed (u₁ : ℝ) (M : Finset Site) (x : N Front) (y : N Back) : Space F u₁ r M :=
  attach p ha hχ u₁ M (N.product x y)

theorem packed_bound (u₁ : ℝ) (M : Finset Site) (x : N Front) (y : N Back) :
    ‖packed p ha hχ u₁ M x y‖ ≤ ‖x‖ * ‖y‖ := by
  refine ((attach p ha hχ u₁ M).le_of_opNorm_le
    (N.norm_push_le _ _ _ _ _ _) (N.product x y)).trans ?_
  rw [one_mul]
  exact N.norm_product_le _ _

theorem evaluate (x : N Front) (y : N Back) (f : Table.Map (Fiber F u₁ r M)) :
    N.eval _ (packed p ha hχ u₁ M x y) f =
      N.eval _ x (N.average y (test p ha hχ f)) := rfl

end Entry

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Occupancy
end
