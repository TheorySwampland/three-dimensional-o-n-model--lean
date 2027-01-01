module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Terminal

/-! Split an actual record by the occupied set in the finite domain. No operation is restricted to a smaller chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical Topology

namespace Activation.Record

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Acceleration.Start (Channel damp damp_bound width_lower width_upper width_zero price_damp)
open Slot (price price_pos)

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ a b c : Wide} {B : ℝ} {X : Finset Site} {n k m j l : ℕ}
    (D : Record F W η θ B X)

open Precision.Shuffle (advance follows splitAt coefficient sign)
variable (x : ℕ → N W) (t : ℝ)

variable {T : Reading W} (sites : W → Finset Site)

def part (hs : Measurable sites) (Y : Finset Site) : N W →L[ℝ] N W :=
  N.push id (fun w => if sites w = Y then (1:ℝ) else 0)
    measurable_id (Measurable.ite (hs (measurableSet_singleton _))
      measurable_const measurable_const) zero_le_one (fun w => by split <;> norm_num)

theorem parts (hs : Measurable sites) (hv : ∀ w, sites w ⊆ X) (μ : N W) :
    ∑ Y ∈ X.powerset, part sites hs Y μ = μ := by
  apply N.ext
  intro f
  rw [map_sum,_root_.sum_apply]
  simp only [part,N.eval_push]
  rw [← map_sum]
  refine congrArg (N.eval W μ) (Table.ext fun w => ?_)
  rw [← Table.eval_apply,map_sum,sum_eq_single_of_mem (sites w) (mem_powerset.mpr (hv w))]
  · rw [Table.eval_apply,N.pull_apply,ite_eq_left rfl,one_mul,id_eq]
  intro Y _ hY
  rw [Table.eval_apply,N.pull_apply,ite_eq_right (Ne.symm hY),zero_mul]

theorem part_mem {used : W → ℕ} {μ : N W} (hs : Measurable sites)
    (h : μ ∈ grade used m) (Y : Finset Site) : part sites hs Y μ ∈ grade used m := by
  intro f hf
  rw [part,N.eval_push]
  exact h _ fun w hw => by rw [N.pull_apply,id_eq,hf w hw,mul_zero]

theorem part_zero {μ : N W} (hs : Measurable sites)
    (h : μ ∈ grade (fun w => (sites w).card) m) {Y : Finset Site} (hm : m < Y.card) :
    part sites hs Y μ = 0 := by
  apply N.ext
  intro f
  rw [part,N.eval_push,map_zero,_root_.zero_apply]
  exact h _ fun w hw => by
    have hv : sites w ≠ Y := fun hh => hm.not_ge (hh ▸ hw)
    rw [N.pull_apply,ite_eq_right hv,zero_mul]

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
