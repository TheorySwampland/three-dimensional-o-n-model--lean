module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Slot.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Part


/-! Joint measurability of local placements with moving centers.
At fixed scales the product bound is independent of the centers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local

open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass price)
open scoped Topology Classical

variable {Ω κ : Type} [MeasurableSpace Ω] {F : Frame κ} {u q v : ℝ}
    {n : ℕ} {L : Ω → Layout F q u n} {σ : Fin n → Spacing}

theorem joint_shift : Measurable fun x : Point 2 × Item => Placement.shift x.1 x.2 := by
  apply measurable_prod_item
  · exact measurable_inl.comp
      (((measurable_fst.comp measurable_snd).add measurable_fst).prodMk
        (measurable_snd.comp measurable_snd))
  exact measurable_inr.comp (((measurable_fst.comp measurable_snd).add measurable_fst).prodMk
    (measurable_snd.comp measurable_snd))

theorem joint_place (a : Spacing) : Measurable fun x : Point 2 × Family =>
    Placement.place x.1 a x.2 :=
  (measurable_each (f := Placement.shift) joint_shift).comp
    (((Flow.Slot.measurable_shrinkBy a).comp measurable_snd).prodMk measurable_fst)

structure Motion (L : Ω → Layout F q u n) (σ : Fin n → Spacing) : Prop where
  fixed : ∀ x i, (L x).scale i = σ i
  measurable : ∀ i, Measurable fun x => (L x).center i

def tariff (F : Frame κ) (σ : Fin n → Spacing) (η : ℝ) :=
  Real.exp η * ∏ i, (σ i).val^(-Placement.loss F η)

theorem tariff_pos (F : Frame κ) (σ : Fin n → Spacing) (η : ℝ) :
    0 < tariff F σ η :=
  mul_pos (Real.exp_pos _) (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (σ i).property _)

variable (h : Motion L σ)

include h

theorem Motion.cost (x : Ω) (η : ℝ) : (L x).cost η = tariff F σ η := by
  simp only [Layout.cost,tariff,h.fixed]

theorem Motion.joint : Measurable fun p : Ω × (Fin n → Flow.Slot.Local F q) =>
    (L p.1).assemble p.2 := by
  have hm : Measurable fun p : Ω × (Fin n → Flow.Slot.Local F q) =>
      (L p.1).families p.2 := by
    refine measurable_pi_iff.mpr fun i => ?_
    simp only [Layout.families,h.fixed]
    exact (joint_place _).comp
      (((h.measurable i).comp measurable_fst).prodMk
        (measurable_subtypeVal.comp ((measurable_pi_apply i).comp measurable_snd)))
  exact ((Placement.measurable_stack _).comp hm).subtype_mk

theorem Motion.ratio (η : ℝ) :
    Measurable fun p : Ω × (Fin n → Flow.Slot.Local F q) => (L p.1).ratio p.2 η :=
  ((Flow.Slot.measurable_price F η).comp (measurable_subtypeVal.comp h.joint)).div
    (Finset.measurable_prod _ fun i _ => (Flow.Slot.measurable_price F η).comp
      (measurable_subtypeVal.comp ((measurable_pi_apply i).comp measurable_snd)))

variable (η : Wide) (hA : 1 ≤ F.protect) (hq : q < 1/2) (W : Fin n → Mass F q)

theorem Motion.readable (t : Table.Map (Flow.Slot.Local F u)) :
    Measurable fun x => N.eval _ ((L x).product η hA hq W) t := by
  let K := tariff F σ η.val
  have hb (p : Ω × (Fin n → Flow.Slot.Local F q)) : |(L p.1).ratio p.2 η.val| ≤ K :=
    ((L p.1).ratio_le p.2 hA hq η.nonneg).trans_eq (h.cost p.1 _)
  let f := N.image _ _ h.joint (h.ratio η.val) (tariff_pos _ _ _).le hb t
  have he : (fun x => N.eval _ ((L x).product η hA hq W) t) =
      (fun x => N.eval _ (N.tensor _ _ W) (N.slice x f)) := by
    funext x
    change N.eval _ ((L x).move η hA hq (N.tensor _ _ W)) t = _
    rw [Layout.move,N.eval_push]
    refine congrArg (N.eval _ _) (Table.ext fun a => ?_)
    rw [N.slice_apply]
    rfl
  rw [he]
  exact N.measurable_averages (N.tensor _ _ W) f

theorem Motion.dominated {μ : Measure Ω} [IsFiniteMeasure μ] :
    Dominated μ (fun x => (L x).product η hA hq W)
      (fun _ => tariff F σ η.val * ∏ i, ‖W i‖) :=
  ⟨fun t => (h.readable η hA hq W t).aestronglyMeasurable,
    .of_forall fun x => ((L x).product_bound η hA hq W).trans_eq
      (congrArg (· * ∏ i, ‖W i‖) (h.cost x _)),integrable_const _⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local
end
