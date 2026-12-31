module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Tower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Display

/-! Recover conditioning on any discrete record as an exact slice.
The posterior tower then gives stationarity for each enlargement,
including those that reveal continuous raw coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open scoped Classical ENNReal ProbabilityTheory

variable {W : Type} {Λ : Finset Site}

def Evidence.record {Y : Type} (f : W → Y) : Evidence W where
  pins := ∅
  code x y := f y = f x
  equiv := ⟨fun _ => rfl,Eq.symm,fun h g => g.trans h⟩

def Evidence.empty (W : Type) := Evidence.record (fun _ : W => ())

variable [MeasurableSpace W]

namespace Weight

variable (w : Weight Λ W)

def law := (base Λ W).withDensity w.value

variable [Fintype W] [MeasurableSingletonClass W]

theorem slice {Y Z : Type} (r : W → Y) (f : Y → Z) (x : (Pattern 2 Λ × W)) :
    w.posterior (.record (f ∘ r)) x =
      Frontier.slice w.law (r ∘ Prod.snd) f (f (r x.2)) := by
  let S : Set (Pattern 2 Λ × W) := Frontier.cell (r ∘ Prod.snd) f (f (r x.2))
  have hs : MeasurableSet S := measurable_snd
    (Set.toFinite {y : W | f (r y) = f (r x.2)}).measurableSet
  let D := Evidence.record (f ∘ r)
  have hp : pin (Λ := Λ) D.pins x = id := by
    funext y
    refine Prod.ext (funext fun i => ?_) rfl
    simp [pin,D,Evidence.record]
  have he : w.piece D x = S.indicator w.value := by
    funext y
    unfold piece
    rw [hp,id_eq]
    rfl
  have hm : w.mass D x = w.law S := by
    rw [mass,he,lintegral_indicator hs,law,withDensity_apply _ hs]
  change w.row D x = _
  rw [row,hp,Measure.map_id]
  change (base Λ W).withDensity ((w.mass D x)⁻¹ • w.piece D x) =
    (w.law S)⁻¹ • w.law.restrict S
  rw [hm,he,withDensity_smul _ (w.measurable.indicator hs),withDensity_indicator hs,law,
    restrict_withDensity hs]

theorem initial [IsProbabilityMeasure w.law] (x : (Pattern 2 Λ × W)) :
    w.posterior (.empty W) x = w.law := by
  have he := w.slice (fun _ => ()) id x
  have hu : Frontier.cell ((fun _ : W => ()) ∘ Prod.snd) id () = (Set.univ : Set (Pattern 2 Λ × W)) :=
    Set.eq_univ_of_forall fun _ => rfl
  simpa only [Frontier.slice,hu,Measure.restrict_univ,measure_univ,inv_one,one_smul] using! he

theorem keep {D F : Evidence W} (h : D.Adds F) (x : (Pattern 2 Λ × W)) :
    w.posterior F ∘ₘ w.posterior D x = w.posterior D x :=
  congrArg (fun K : Kernel (Pattern 2 Λ × W) (Pattern 2 Λ × W) => K x) (w.tower h)

theorem stationary [IsProbabilityMeasure w.law] (D : Evidence W) :
    w.posterior D ∘ₘ w.law = w.law := by
  obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure w.law
  have he : (Evidence.empty W).Adds D := ⟨empty_subset _,fun _ _ _ => rfl⟩
  simpa only [w.initial] using w.keep he x

theorem forget {D F : Evidence W} (h : D.Adds F) :
    w.posterior D ∘ₖ w.posterior F = w.posterior D := by
  ext x s hs
  rw [Kernel.comp_apply' _ _ _ hs]
  have he : (fun y => w.posterior D y s) =ᵐ[w.posterior F x] fun _ => w.posterior D x s := by
    filter_upwards [w.stay F x] with y hy
    rw [w.same D (h.same hy)]
  rw [lintegral_congr_ae he,lintegral_const,measure_univ,mul_one]

end Weight

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw
end
