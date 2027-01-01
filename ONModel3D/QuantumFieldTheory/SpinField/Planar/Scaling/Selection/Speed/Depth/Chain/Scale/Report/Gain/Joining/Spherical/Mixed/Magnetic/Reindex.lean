module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Mirror

/-! A measurable involution of labelled spherical graphs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Graph

open Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

theorem mirror_mirror (g : Graph) : g.mirror.mirror = g := by
  apply code.injective
  exact Sigma.ext rfl (heq_of_eq (Prod.ext (funext fun i => mirror_twice (g.word.2 i))
    (Subtype.ext (funext fun i => Atlas.flip_twice (g.pole i)))))

theorem measurable_mirrorItem : Measurable mirrorItem := by
  have hp : Measurable Atlas.reflect := by
    refine measurable_pi_iff.mpr fun i => ?_
    by_cases h : i = 0
    · simpa only [Atlas.reflect,ite_eq_left h,Pi.neg_apply] using! (measurable_pi_apply (X := fun _ : Fin 3 => ℝ) i).neg
    simpa only [Atlas.reflect,ite_eq_right h] using! (measurable_pi_apply (X := fun _ : Fin 3 => ℝ) i)
  let f {Y : Type} (x : Point 2 × Spacing × Y) := (Atlas.reflect x.1,x.2)
  have h (Y : Type) [MeasurableSpace Y] : Measurable (f (Y := Y)) :=
    (hp.comp measurable_fst).prodMk measurable_snd
  have he : mirrorItem = Sum.elim (Sum.inl ∘ f) (Sum.inr ∘ f) := by
    funext t
    cases t <;> rfl
  rw [he]
  exact (measurable_inl.comp (h (Fin 2))).sumElim (measurable_inr.comp (h ℕ))

theorem measurable_mirror : Measurable mirror := by
  refine measurable fun n => ?_
  have hm : Measurable (fun x : (Fin n → Item) × Poles n => mirrorItem ∘ x.1) :=
    measurable_pi_iff.mpr fun i => measurable_mirrorItem.comp
      ((measurable_pi_apply i).comp measurable_fst)
  have hp : Measurable (fun x : (Fin n → Item) × Poles n =>
      (⟨Atlas.flip ∘ x.2.val,fun i => (Atlas.flip_norm _).trans (x.2.property i)⟩ : Poles n)) :=
    (measurable_pi_iff.mpr fun i => Atlas.flip_continuous.measurable.comp
      ((measurable_pi_apply i).comp (measurable_subtypeVal.comp measurable_snd))).subtype_mk
  exact (measurable_assemble n).comp (hm.prodMk hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Graph
end
