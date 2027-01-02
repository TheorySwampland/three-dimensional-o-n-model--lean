module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Occupancy.Product

/-! Keep the actual assignment on the visited positions. The remaining tensor is selected by the label, independently of the external support used later. -/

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

variable (p : ↥V → Z) (ha : η.val ≤ a.val) (hχ : η.val ≤ χ.val)

def mask (J : Finset ↥V) : Table.Map Front →L[ℝ] Table.Map Front :=
  N.pull id (fun x : Front => if x.1.seen = J then 1 else 0) measurable_id
    (Measurable.ite (measurable_fst (show MeasurableSet {l : Label ↥V Z | l.seen = J}
      from trivial)) measurable_const measurable_const)
    zero_le_one (fun _ => by split <;> norm_num)

theorem selected (f : Finset ↥V → Table.Map Front) (x : Front) :
    (∑ J, mask J (f J)) x = f x.1.seen x := by
  rw [← Table.eval_apply,map_sum,sum_eq_single_of_mem x.1.seen (mem_univ _)]
  · rw [Table.eval_apply,mask,N.pull_apply,ite_eq_left rfl,one_mul,id_eq]
  intro J _ hJ
  rw [Table.eval_apply,mask,N.pull_apply,ite_eq_right hJ.symm,zero_mul]

theorem matched (x : Front) (y : N Back) (f : Table.Map (Fiber F u₁ r M))
    (k : Table.Map Back)
    (hk : ∀ q : Back, frozenPrice χ q * k q =
      Slot.price F η.val (Translation.Reversal.Monomial.join x.2.val q) * f (clip F u₁ r M (Translation.Reversal.Monomial.join x.2.val q))) :
    Slot.price F a.val x.2.val * N.average y (test p ha hχ f) x =
      if matchesPin p x.1 then N.eval _ y k else 0 := by
  have he : Slot.price F a.val x.2.val • N.slice x (test (Y := Y) (v := v) p ha hχ f) =
      if matchesPin p x.1 then k else 0 := by
    refine Table.ext fun q => mul_left_cancel₀ (frozenPrice_pos χ q).ne' ?_
    have hv : (Slot.price F a.val x.2.val • N.slice x (test p ha hχ f)) q =
        Slot.price F a.val x.2.val * test p ha hχ f (x,q) :=
      (map_smul (Table.eval q) _ _).trans (by rw [smul_eq_mul,Table.eval_apply,N.slice_apply])
    rw [hv,mul_left_comm,price_test]
    by_cases h : matchesPin p x.1
    · simp only [ite_eq_left h]
      exact (hk q).symm
    simp only [ite_eq_right h]
    change 0 = _ * (0:ℝ)
    rw [mul_zero]
  rw [N.average_apply,← smul_eq_mul,← map_smul,he]
  split
  · rfl
  exact map_zero _

end Entry

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Occupancy
end
