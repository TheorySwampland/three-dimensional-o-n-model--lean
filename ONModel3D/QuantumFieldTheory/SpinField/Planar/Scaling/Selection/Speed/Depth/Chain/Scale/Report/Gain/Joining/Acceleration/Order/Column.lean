module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Result

/-! The chosen order for a subset reads only the low fields
at its own sites, both for a singleton and for the product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order

open Filter
open scoped Topology

open scoped NNReal ENNReal
open Finset Function

open Network Network.Flow

open Support (Space)
open Start
open scoped Classical

variable {κ L : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {F : Frame κ} {u r H δ q ε : ℝ} {η : Wide}
    {m a N i j d : ℕ} {W W' : Set Site}
    {X Y : Finset Site} {D : Finset (Finset Site)}

set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 650000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {θ : Wide} {B : ℝ} (S : Source F u r θ V) {v w : V}
    (hs : ∀ x ∈ X, S.column x v = S.column x w)
include hs


theorem product_eq (e : Fin d ≃ ↥X) :
    S.product e (fun _ => v) = S.product e (fun _ => w) := by
  exact congrArg ((layout F S.pos S.lower e).product θ S.protect S.small)
    (funext fun l => hs (e l).val (e l).property)

theorem chosen_eq (he : X.card = d) :
    S.chosen X d he (fun _ => v) = S.chosen X d he (fun _ => w) := by
  cases d with
  | zero => exact product_eq S hs _
  | succ d =>
    cases d with
    | zero =>
      obtain ⟨x,rfl⟩ := card_eq_one.mp he
      rw [← S.seed_exact,← S.seed_exact,S.seed_singleton,S.seed_singleton]
      simp only [Source.place,ContinuousLinearMap.comp_apply,hs x (mem_singleton_self x)]
    | succ d => exact product_eq S hs _

theorem seed_eq (l : ℕ) : S.seed X l (fun _ => v) = S.seed X l (fun _ => w) := by
  rw [Source.seed,_root_.sum_apply,_root_.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  have he := mem_powersetCard.mp i.property
  change deposit F u r he.1 (S.chosen i.val l he.2 (fun _ => v)) =
    deposit F u r he.1 (S.chosen i.val l he.2 (fun _ => w))
  exact congrArg _ (chosen_eq S (fun x hx => hs x (he.1 hx)) he.2)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order
end
