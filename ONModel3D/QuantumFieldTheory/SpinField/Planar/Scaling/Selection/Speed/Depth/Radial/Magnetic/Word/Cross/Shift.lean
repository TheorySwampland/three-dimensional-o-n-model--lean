module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross.Transfer

/-! The translated initial window of the history has exactly the
same law as the original box. All terminal channels, including
the inserted noise, disappear in this marginal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross

open Recovery.Layer.Band.Tree (combine)
open Recovery.Layer.Band (window measurable_window)
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open MeasureTheory Finset Reference
open Meet.Restart.Layer (shift_preserves)
open scoped Classical
variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {D L N R₀ : ℕ} (P : Place D L N R₀) (K : Site → Word A R₀ → Law A)
    {q : Letters A}

omit [Nonempty A] in
theorem window_mean (μ : Measure (Site → A)) [IsFiniteMeasure μ] (S : Finset Site)
    (f : (↥S → A) → ℝ) :
    ∑ w, μ.real {u | window S u = w} * f w = ∫ t, f (window S t) ∂μ := by
  refine Eq.trans ?_ (Ring.mapped μ (measurable_window S) f)
  refine sum_congr rfl fun w _ => ?_
  rw [map_measureReal_apply (measurable_window S) (measurableSet_singleton w)]
  rfl

omit [Nonempty A] in
theorem view_push (hq : Homogeneous q) (hL : L ≤ N) :
    Push (actual K q.toMeasure hL) (entries q (box (4*D))) P.view := by
  intro f
  let S := box (combine N R₀)
  let T := box (4*D)
  let g := fun w : ↥S → A => f (fun i => w ⟨i.val-P.z,P.covers i.val i.property⟩)
  change ∑ x, actual K q.toMeasure hL x * g (raw x) =
    ∑ y, q.toMeasure.real {u | window T u = y} * f y
  rw [weighted_sum,window_mean,window_mean]
  have he := shift_preserves hq (-P.z)
  have hm : Measurable (fun t => f (window T t)) :=
    (measurable_of_finite f).comp (measurable_window T)
  refine Eq.trans ?_ ((integral_map (μ := q.toMeasure) he.measurable.aemeasurable
    hm.aestronglyMeasurable).symm.trans ?_)
  · refine integral_congr_ae (.of_forall fun x => ?_)
    apply congrArg f
    funext i
    change x (i.val-P.z) = x (-P.z+i.val)
    rw [sub_eq_add_neg,add_comm]
  rw [he.map_eq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross
end
