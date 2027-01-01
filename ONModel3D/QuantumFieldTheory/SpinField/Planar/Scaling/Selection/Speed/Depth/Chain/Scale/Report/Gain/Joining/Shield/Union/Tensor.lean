module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Union.Point

/-! Tensor two measurable signed channels without assuming their dependence on the input is measurable in total variation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation.Record

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested swap)
open Acceleration.Start (Channel damp width_step width_lower width_upper price_damp)
open Slot (price price_pos)

variable {κ W U V : Type} [MeasurableSpace W] [MeasurableSpace U] [MeasurableSpace V]
    {F : Frame κ} {η θ : Wide} {B C K : ℝ} {X Y Z : Finset Site}
    {n k p q : ℕ} {D : Record F W η θ B X} {E : Record F U η θ C Y}
    {R : Record F V η θ K Z} {a b : Wide}

namespace Union

open Scaling.Selection.Letter.Period.Magnetic.N (Stable determine)
open Filter

variable {A P : Type} [MeasurableSpace A] [MeasurableSpace P] (L : Channel W A B) (J : Channel U P C)

private def readable : Submodule ℝ (Table.Map (A × P)) where
  carrier := {f | Measurable fun w : W × U => N.eval _ (N.product (L.run w.1) (J.run w.2)) f}
  zero_mem' := by simp only [Set.mem_ofPred_eq,map_zero]; exact measurable_const
  add_mem' := by
    intro f g hf hg
    simp only [Set.mem_ofPred_eq,map_add]
    exact Measurable.add hf hg
  smul_mem' := by
    intro c f hf
    simp only [Set.mem_ofPred_eq,map_smul,smul_eq_mul]
    exact Measurable.const_mul hf _

theorem measurable_tensor (f : Table.Map (A × P)) :
    Measurable fun w : W × U => N.eval _ (N.product (L.run w.1) (J.run w.2)) f := by
  have hr : Stable (readable L J) := by
    intro u g A hu hA ht
    refine measurable_of_tendsto_metrizable
      (f := fun n (w : W × U) => N.eval _ (N.product (L.run w.1) (J.run w.2)) (u n))
      (fun n => hu n) (tendsto_pi_nhds.mpr fun _ => N.bounded_convergence _ hA ht)
  have he (s : Set A) (t : Set P) (hs : MeasurableSet s) (ht : MeasurableSet t) :
      N.test (hs.prod ht) ∈ readable L J := by
    change Measurable fun w : W × U => N.eval _ (N.product (L.run w.1) (J.run w.2)) (N.test (hs.prod ht))
    simp only [N.product_factor _ _ hs ht]
    exact ((L.test _).comp measurable_fst).mul ((J.test _).comp measurable_snd)
  refine determine (readable L J) hr generateFrom_prod.symm isPiSystem_prod ?_ ?_ f
  · simpa only [Set.univ_prod_univ] using he Set.univ Set.univ .univ .univ
  · rintro _ ⟨s,hs,t,ht,rfl⟩ _
    exact he s t hs ht

def tensor : Channel (W × U) (A × P) (B*C) where
  run w := N.product (L.run w.1) (J.run w.2)
  test := measurable_tensor L J
  nonneg := mul_nonneg L.nonneg J.nonneg
  cost _ := (N.norm_product_le ..).trans
    (mul_le_mul (L.cost _) (J.cost _) (norm_nonneg _) L.nonneg)

theorem tensor_product (x : N W) (y : N U) :
    (tensor L J).push (N.product x y) = N.product (L.push x) (J.push y) := by
  apply N.ext_rect
  intro s t hs ht
  rw [Channel.push_eval,N.eval_product,N.product_factor _ _ hs ht,Channel.push_eval,Channel.push_eval]
  conv_rhs => rw [mul_comm (N.eval _ x _),← smul_eq_mul,← map_smul]
  refine congrArg _ (Table.ext fun w => ?_)
  rw [N.average_apply]
  change _ = N.eval _ y (J.testTable (N.test ht)) * N.eval _ (L.run w) (N.test hs)
  conv_rhs => rw [mul_comm (N.eval _ y _),← smul_eq_mul,← map_smul]
  refine congrArg _ (Table.ext fun u => ?_)
  rw [N.slice_apply]
  exact N.product_factor (L.run w) (J.run u) hs ht

end Union
end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
