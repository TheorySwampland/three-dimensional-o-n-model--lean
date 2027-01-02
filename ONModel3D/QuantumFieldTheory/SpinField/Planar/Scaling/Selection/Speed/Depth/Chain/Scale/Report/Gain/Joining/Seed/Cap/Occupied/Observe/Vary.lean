module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Observe.Transform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Borel.Raw.Slice

/-! A moving chart may itself depend measurably on a third graph. Products of moving polynomials remain measurable under every admissible probe. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Observe

open Network Network.Flow Network.Flow.Mark Spherical
open Spherical.Mixed.Borel.Raw
open scoped Classical

variable {X : Type} [MeasurableSpace X] {f g : X → Space ℝ} {z w : X → Atlas.Space}

theorem vary (hf : Moving f)
    (a : X → Space ℝ →ₐ[ℝ] Space ℝ) (u : X → Leg → Leg)
    (hu : ∀ y : X → Leg, Measurable y → Measurable (fun x => u x (y x)))
    (ha : ∀ x y, a x (token ℝ y) = token ℝ (u x y)) : Moving (fun x => a x (f x)) := by
  intro Q hQ
  refine hf (fun x => (Q x).comp (a x).toLinearMap) ?_
  intro α y hy t
  have he (x : X) :
      a x (t.map (token ℝ ∘ y x)).prod = (t.map (token ℝ ∘ u x ∘ y x)).prod := by
    induction t using Multiset.induction_on with
    | empty => simp only [Multiset.map_zero,Multiset.prod_zero,map_one]
    | cons i t ih =>
      rw [Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,Multiset.prod_cons,map_mul,ih,
        Function.comp_apply,ha]
      rfl
  change Measurable fun x => Q x (a x (t.map (token ℝ ∘ y x)).prod)
  simp_rw [he]
  exact hQ (fun x => u x ∘ y x) (fun i => hu _ (hy i)) t

theorem varying_chart (hf : Moving f) (q : Sphere) (hz : Measurable z) (hw : Measurable w) :
    Moving (fun x => Mixed.lift ℝ (z x) (w x) (affine ℝ q (f x))) := by
  refine vary (Moving.map hf _ _ (measurable_apply q) (affine_token ℝ q))
    (fun x => Mixed.lift ℝ (z x) (w x)) (fun x => Mixed.leg (z x) (w x)) ?_
    (fun x => Mixed.lift_token ℝ (z x) (w x))
  intro y hy
  exact (Mixed.measurable_change hz hw hy.fst).prodMk
    ((((measurable_subtypeVal.comp (Mixed.measurable_scale hz hw hy.fst)).mul
      (measurable_subtypeVal.comp hy.snd.fst)).subtype_mk).prodMk hy.snd.snd)

theorem multiply (hf : Moving f) (hg : Moving g) : Moving (fun x => f x * g x) := by
  intro Q hQ
  refine hf (fun x => (Q x).comp (LinearMap.mulRight ℝ (g x))) ?_
  intro α u hu s
  refine hg (fun x => (Q x).comp (LinearMap.mul ℝ _ (s.map (token ℝ ∘ u x)).prod)) ?_
  intro β v hv t
  let y : X → α ⊕ β → Leg := fun x => Sum.elim (u x) (v x)
  have hy : ∀ i, Measurable fun x => y x i := by
    rintro (i|i)
    · exact hu i
    exact hv i
  have hm := hQ y hy (s.map Sum.inl + t.map Sum.inr)
  simp only [Multiset.map_add,Multiset.map_map,Multiset.prod_add] at hm
  exact hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Observe
end
