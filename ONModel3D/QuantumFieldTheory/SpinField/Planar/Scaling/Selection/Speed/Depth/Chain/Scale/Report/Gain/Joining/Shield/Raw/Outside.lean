module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Boundary

/-! Exterior information consists of observations constant on a
fixed record. Equality in law after a record exchange gives the
conditional integral identity against any such bounded multiplier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open scoped Classical ENNReal ProbabilityTheory

variable {W : Type} [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    {Λ : Finset Site} {D F : Evidence W} {w v : Weight Λ W}
    {x y : Pattern 2 Λ × W}

open Frontier (Bounded Reads Exterior)
variable {A : Type} {a : Draw Λ W → A} {t : Exchange Λ W} {f g : Draw Λ W → ℝ}

theorem Exchange.Trades.equal (h : t.Trades w v D F x y a) (hf : Bounded f) (hr : Reads a f) :
    (∫ z, f z ∂w.posterior D x) = ∫ z, f z ∂v.posterior F y := by
  have hs := fun (μ : Measure (Draw Λ W)) => integral_eq_lintegral_of_nonneg_ae (μ := μ)
    (.of_forall hf.lower) hf.measurable.aestronglyMeasurable
  rw [hs,hs]
  exact congrArg ENNReal.toReal
    (h.test _ hf.measurable.ennreal_ofReal fun x y ha => congrArg _ (hr x y ha))

def Evidence.outside (Λ : Finset Site) (D : Evidence W) : Exterior (Draw Λ W) where
  info := {
    MeasurableSet' := fun s => ∀ x y, D.same x y → (x ∈ s ↔ y ∈ s)
    measurableSet_empty := fun _ _ _ => Iff.rfl
    measurableSet_compl := fun _ h x y he => not_congr (h x y he)
    measurableSet_iUnion := by
      intro s hs x y he
      rw [Set.mem_iUnion,Set.mem_iUnion]
      exact exists_congr fun i => hs i x y he }

omit [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W] in
theorem Evidence.uses :
    Measurable[(D.outside Λ).info] f ↔ ∀ x y, D.same x y → f x = f y := by
  constructor
  · intro h x y he
    have hm : ∀ u v, D.same u v → (u ∈ f ⁻¹' {f y} ↔ v ∈ f ⁻¹' {f y}) :=
      h (measurableSet_singleton _)
    exact (hm x y he).mpr rfl
  intro h s _
  change ∀ x y, D.same x y → (f x ∈ s ↔ f y ∈ s)
  intro x y he
  rw [h x y he]

theorem Weight.factor (w : Weight Λ W) [IsProbabilityMeasure w.law] (D : Evidence W) (hf : Bounded f) (hg : Bounded g)
    (hm : Measurable[(D.outside Λ).info] g) :
    (∫ x, (∫ y, f y ∂w.posterior D x) * g x ∂w.law) = ∫ x, f x * g x ∂w.law := by
  refine Eq.trans (integral_congr_ae ?_) ((hf.mul hg).invariant _ (w.stationary D))
  refine .of_forall fun x => ?_
  dsimp only
  rw [← integral_mul_const]
  refine integral_congr_ae ?_
  filter_upwards [w.stay D x] with y hy
  exact congrArg (f y * ·) (Evidence.uses.mp hm x y hy)

theorem transfer [IsProbabilityMeasure w.law] (hf : Bounded f) (hg : Bounded g) (hm : Measurable[(D.outside Λ).info] g)
    (he : ∀ x, (∫ y, f y ∂w.posterior D x) = ∫ y, f y ∂v.posterior F x) :
    (∫ x, (∫ y, f y ∂v.posterior F x) * g x ∂w.law) = ∫ x, f x*g x ∂w.law := by
  simp_rw [← he]
  exact w.factor D hf hg hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw
end
