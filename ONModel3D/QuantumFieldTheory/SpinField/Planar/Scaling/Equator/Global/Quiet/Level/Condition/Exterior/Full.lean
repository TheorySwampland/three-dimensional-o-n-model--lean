module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Field.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Centered.Reading

/-! Observe any finite spin marginal and a finite family of Gaussian
reports supported there. Only the spin marginal enters the result.
A density on the spins can first be applied to the initial law, or
applied to the table after recording all the reports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Change

open MeasureTheory Finset StatisticalMechanics
open LayerBridge.Exterior (read continuous_read)
open Equator.Window.Ramp
open White (Sample Tag base noise record On)
open NonGaussian (betaChi)
open scoped ENNReal

variable {Λ : Finset Site} {D : Finset Tag} {ν : Channel.State} {X : ℝ}

def localRecord (X : ℝ) (Λ : Finset Site) (p : Pattern 2 Λ × (Tag → Channel.Vector)) : Sample :=
  record X (fillRegion Λ PhaseDiagram.XY.aligned p.1,p.2)

theorem localRecord_meas (X : ℝ) (Λ : Finset Site) : Measurable (localRecord X Λ) :=
  (White.measurable_record X).comp (((continuous_fill Λ _).measurable.comp
    measurable_fst).prodMk measurable_snd)

theorem local_lintegral (ν : Channel.State) (X : ℝ) (hd : ∀ j ∈ D, j.1 ∈ Λ)
    {F : Sample → ℝ≥0∞} (hf : Measurable F) (hon : On Λ D F) :
    (∫⁻ p, F p ∂White.law ν X) = ∫⁻ p, F (localRecord X Λ p)
      ∂(ν.toMeasure.map (read Λ)).prod noise := by
  have hr : MeasurePreserving (read Λ) ν.toMeasure (ν.toMeasure.map (read Λ)) :=
    ⟨(continuous_read Λ).measurable,rfl⟩
  have hp := hr.prod (MeasurePreserving.id noise)
  have hr' : Measurable fun p => F (localRecord X Λ p) := hf.comp (localRecord_meas X Λ)
  rw [← (White.preserving ν X).lintegral_comp hf,← hp.lintegral_comp hr']
  refine lintegral_congr fun p => hon _ _ ?_ ?_
  · intro i hi
    simp [record,localRecord,fillRegion,hi,LayerBridge.Exterior.read]
  · intro j hj
    change White.signal X j p.1 + p.2 j = White.signal X j
      (fillRegion Λ PhaseDiagram.XY.aligned (read Λ p.1)) + p.2 j
    simp [White.signal,Channel.signal,fillRegion,hd j hj,LayerBridge.Exterior.read]

private theorem against {f : Pattern 2 Λ → ℝ} (hm : Measurable f)
    (h : ν.toMeasure.map (read Λ) = (reference 2 Λ).withDensity (fun η => ENNReal.ofReal (f η)))
    (X : ℝ) (hd : ∀ j ∈ D, j.1 ∈ Λ) {F : Sample → ℝ≥0∞} (hf : Measurable F) (hon : On Λ D F) :
    (∫⁻ p, F p ∂White.law ν X) = ∫⁻ p, ENNReal.ofReal (f p.1) * F (localRecord X Λ p)
      ∂(reference 2 Λ).prod noise := by
  rw [local_lintegral ν X hd hf hon,h,prod_withDensity_left hm.ennreal_ofReal]
  exact lintegral_withDensity_eq_lintegral_mul _ (hm.ennreal_ofReal.comp measurable_fst)
    (hf.comp (localRecord_meas X Λ))

theorem full_lintegral {f : Pattern 2 Λ → ℝ} (hm : Measurable f) (hn : ∀ η, 0 < f η)
    (h : ν.toMeasure.map (read Λ) = (reference 2 Λ).withDensity (fun η => ENNReal.ofReal (f η)))
    (X : ℝ) (hd : ∀ j ∈ D, j.1 ∈ Λ) {F : Sample → ℝ≥0∞} (hf : Measurable F) (hon : On Λ D F) :
    (∫⁻ p, F p ∂White.law ν X) = ∫⁻ p, F p * ENNReal.ofReal (f (read Λ p.1) *
      Real.exp (∑ j ∈ D, White.entry X j p)) ∂base := by
  let μ := volumeLaw betaChi (neighborhood Λ) 0 (PhaseDiagram.XY.aligned)
  have hu : ResamplesWindow betaChi Λ μ := fun G =>
    integral_resample_of_interior betaChi (Subset.refl _) 0 _ (observe G)
  let q := windowDensity 2 Λ (betaChi,μ)
  have hq (η) : 0 < q η := windowDensity_pos _ _ _
  let r (η) := f η / q η
  have hr : Measurable r := hm.div q.continuous.measurable
  let G := fun p : Sample => F p * ENNReal.ofReal (r (read Λ p.1))
  have hg : Measurable G := hf.mul ((hr.comp ((continuous_read _).measurable.comp
    measurable_fst)).ennreal_ofReal)
  have hw : On Λ D G := by
    intro p z ht hw
    exact congrArg₂ (· * ·) (hon _ _ ht hw) (congrArg (fun η => ENNReal.ofReal (r η))
      (funext fun i => ht i.val i.property))
  have he (η) : ENNReal.ofReal (r η) * ENNReal.ofReal (q η) = ENNReal.ofReal (f η) := by
    rw [← ENNReal.ofReal_mul (div_pos (hn η) (hq η)).le]
    exact congrArg ENNReal.ofReal (div_mul_cancel₀ _ (hq η).ne')
  have hh : (∫⁻ p, F p ∂White.law ν X) = ∫⁻ p, G p ∂White.law μ X := by
    rw [against hm h X hd hf hon,against q.continuous.measurable (marginal_eq_withDensity hu)
      X hd hg hw]
    refine lintegral_congr fun p => ?_
    simp only [G,localRecord,record,read_fill,← he]
    ac_rfl
  rw [hh,White.full X hu hd hg hw]
  refine lintegral_congr fun p => ?_
  change F p * ENNReal.ofReal (r (read Λ p.1)) * ENNReal.ofReal
    (q (read Λ p.1) * Real.exp _) = _
  rw [ENNReal.ofReal_mul (hq _).le,ENNReal.ofReal_mul (hn _).le,← he]
  ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Change
end
