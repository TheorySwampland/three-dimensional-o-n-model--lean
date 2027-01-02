module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Borel.Raw.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Affine

/-! Closure under each measurable substitution of free legs.
The second chart and its affine normalization are fixed while
the graph varies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Observe

open Network Network.Flow Network.Flow.Mark Spherical
open Spherical.Mixed.Borel.Raw
open Spherical.Mixed (Graph)
open scoped Classical

variable {X : Type} [MeasurableSpace X] {f : X → Space ℝ}

theorem Moving.map (hf : Moving f) (a : Space ℝ →ₐ[ℝ] Space ℝ) (u : Leg → Leg)
    (hu : Measurable u) (ha : ∀ x, a (token ℝ x) = token ℝ (u x)) :
    Moving (fun x => a (f x)) := by
  intro Q hQ
  refine hf (fun x => (Q x).comp a.toLinearMap) ?_
  intro α y hy t
  have he (x : X) :
      a (t.map (token ℝ ∘ y x)).prod = (t.map (token ℝ ∘ u ∘ y x)).prod := by
    induction t using Multiset.induction_on with
    | empty => simp only [Multiset.map_zero,Multiset.prod_zero,map_one]
    | cons i t ih =>
      rw [Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,Multiset.prod_cons,map_mul,ih,Function.comp_apply,ha]
      rfl
  change Measurable fun x => Q x (a (t.map (token ℝ ∘ y x)).prod)
  simp_rw [he]
  exact hQ (fun x => u ∘ y x) (fun i => hu.comp (hy i)) t

theorem measurable_apply (q : Sphere) : Measurable (placeLeg q) :=
  ((measurable_const (a := q.1)).add ((measurable_const (a := q.2.val)).smul measurable_fst)).prodMk
    ((((measurable_subtypeVal.comp measurable_snd.fst).const_mul q.2.val).subtype_mk).prodMk
      measurable_snd.snd)

theorem measurable_leg (z w : Atlas.Space) : Measurable (Mixed.leg z w) :=
  (Mixed.measurable_change measurable_const measurable_const measurable_fst).prodMk
    ((((measurable_subtypeVal.comp (Mixed.measurable_scale measurable_const measurable_const
      measurable_fst)).mul (measurable_subtypeVal.comp measurable_snd.fst)).subtype_mk).prodMk
        measurable_snd.snd)

theorem Moving.chart (hf : Moving f) (q : Sphere) (z w : Atlas.Space) :
    Moving (fun x => Mixed.lift ℝ z w (affine ℝ q (f x))) :=
  Moving.map (Moving.map hf _ _ (measurable_apply q) (affine_token ℝ q)) _ _
    (measurable_leg z w) (Mixed.lift_token ℝ z w)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Observe
end
