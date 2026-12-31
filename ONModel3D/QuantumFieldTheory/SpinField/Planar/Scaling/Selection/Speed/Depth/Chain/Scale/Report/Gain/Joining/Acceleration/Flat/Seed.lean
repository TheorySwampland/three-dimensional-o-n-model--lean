module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Flat.Chosen

/-! Translating the deposited source preserves the
distribution of all orders of activation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Filter
open scoped Topology


open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Network.Flow.Slot (price price_pos Mass Local ValidLocal)
open Letter.Period.Magnetic (N)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v r s : ℝ} {X Y : Finset Site} {n : ℕ}
open Letter.Period.Magnetic.Placement (translate translate_price center_shift last_shift
  first_shift hole_shift measurable_translate stack empty)
open Critical (Spacing)
variable {z : Site}
open Support (Carrier Fiber Space displace slide)
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {η θ : Wide} {B : ℝ} {k l m : ℕ} {X' Y' : Finset Site}
namespace Source

variable (S : Source F u r θ V) {w : V}
    (hw : ∀ i j, S.column i w = S.column j w)
include hw

open Finset

theorem seed_slide (e : Register.shift z X = Y) (l : ℕ) :
    S.seed Y l (fun _ => w) = relay e (S.seed X l (fun _ => w)) := by
  rw [seed,seed,_root_.sum_apply,_root_.sum_apply,map_sum]
  symm
  refine Fintype.sum_equiv (Register.slice e l) _ _ fun i => ?_
  have hx := mem_powersetCard.mp i.property
  have hy := mem_powersetCard.mp ((Register.slice e l) i).property
  have he : Register.shift z i.val = (Register.slice e l i).val := rfl
  change relay e (deposit F u r hx.1 (S.chosen i.val l hx.2 (fun _ => w))) =
    deposit F u r hy.1 (S.chosen _ l hy.2 (fun _ => w))
  rw [relay_deposit e he hx.1 hy.1,S.chosen_slide hw he hx.2 hy.2]

end Source


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
