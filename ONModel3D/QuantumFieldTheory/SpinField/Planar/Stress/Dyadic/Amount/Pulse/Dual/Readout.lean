module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Dual.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision.Ratio

/-!
# Finite observations of the white report experiment

A record encodes exactly the indicated spin and noise labels. Its
measurable decoder need agree with the input only on those labels.
Consequently the likelihood on the finite record is obtained by
evaluating the full likelihood at any decoded sample.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Register

open MeasureTheory InformationTheory ProbabilityTheory Filter StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Critical NonGaussian Scaling.Equator.Window.Ramp
open scoped ENNReal Classical


variable {Ω : Type} [MeasurableSpace Ω]

structure Readout (J : Finset Site) (D : Finset White.Tag) (Ω : Type) [MeasurableSpace Ω] where
  take : White.Sample → Ω
  put : Ω → White.Sample
  measured : Measurable take
  restored : Measurable put
  on : White.On J D take
  spin : ∀ p i, i ∈ J → (put (take p)).1 i = p.1 i
  noise : ∀ p i, i ∈ D → (put (take p)).2 i = p.2 i

variable {J U : Finset Site} {D : Finset White.Tag} (q : Readout J D Ω)
    {ν : ProbabilityMeasure (SpinConfiguration 2)} (X : ℝ)

theorem Readout.density (hν : ResamplesWindow betaChi U ν) (hJ : J ⊆ U)
    (hD : ∀ j ∈ D, j.1 ∈ U) :
    (White.law ν X).map q.take =
      (White.base.map q.take).withDensity
        (fun z => ENNReal.ofReal (White.density ν X U J D (q.put z))) := by
  have hm : Measurable fun z => ENNReal.ofReal (White.density ν X U J D (q.put z)) :=
    ((White.measurable_density ν X U J D).comp q.restored).ennreal_ofReal
  ext s hs
  rw [Measure.map_apply q.measured hs,withDensity_apply _ hs,
    ← lintegral_indicator hs,lintegral_map (hm.indicator hs) q.measured,
    ← lintegral_indicator_one (q.measured hs)]
  have hu : White.On J D ((q.take ⁻¹' s).indicator fun _ => (1 : ℝ≥0∞)) := by
    intro p p' ht hn
    simp only [Set.indicator,Set.mem_preimage,q.on p p' ht hn]
  refine (White.observed X hν hJ hD (measurable_const.indicator (q.measured hs)) hu).trans ?_
  refine lintegral_congr fun p => ?_
  have hf := White.density_on ν X J hD (q.put (q.take p)) p (q.spin p) (q.noise p)
  by_cases h : q.take p ∈ s <;> simp [Set.indicator,h,hf]

theorem Readout.kl (hν : ResamplesWindow betaChi U ν) (hJ : J ⊆ U)
    (hD : ∀ j ∈ D, j.1 ∈ U) :
    klDiv ((White.law ν X).map q.take) (White.base.map q.take) =
      ENNReal.ofReal (Dual.cost White.same White.base (White.law ν X) (White.labels J D)) := by
  let f z := White.density ν X U J D (q.put z)
  have hp : IsProbabilityMeasure ((White.law ν X).map q.take) :=
    (Measure.isProbabilityMeasure_map_iff q.measured.aemeasurable).mpr inferInstance
  have hq : IsProbabilityMeasure (White.base.map q.take) :=
    (Measure.isProbabilityMeasure_map_iff q.measured.aemeasurable).mpr inferInstance
  have h₁ : MeasurePreserving q.take (White.law ν X) ((White.law ν X).map q.take) :=
    ⟨q.measured,rfl⟩
  have h₂ : White.base.map q.take =
      (White.base.map q.take).withDensity (fun _ => ENNReal.ofReal 1) := by simp
  have h₃ (p) : f (q.take p) / 1 = White.density ν X U J D p :=
    (div_one _).trans (White.density_on ν X J hD _ _ (q.spin p) (q.noise p))
  have h₄ : Integrable (fun p => Real.log (f (q.take p) / 1)) (White.law ν X) := by
    simp only [h₃]
    exact White.log_integrable ..
  have he := Posterior.Precision.klDiv_ratio
    (f := f) (g := fun _ => 1)
    ((White.measurable_density ν X U J D).comp q.restored) measurable_const
    (fun _ => White.density_pos ..) (fun _ => one_pos) (q.density X hν hJ hD) h₂ h₁ h₄
  rw [White.cost_eq X hν hJ hD,he]
  simp only [h₃]

theorem cost_nonneg (hν : ResamplesWindow betaChi U ν) (hJ : J ⊆ U)
    (hD : ∀ j ∈ D, j.1 ∈ U) :
    0 ≤ Dual.cost White.same White.base (White.law ν X) (White.labels J D) := by
  rw [White.cost_eq X hν hJ hD]
  have h := (White.law_density X hν hJ hD).bound (Dual.Test.zero _) (fun _ _ _ => rfl)
  simpa [Dual.Test.value,Dual.Test.zero,Dual.Test.logMean] using h

def Readout.add (V : Finset Site) : Readout (J ∪ V) D (Ω × Pattern 2 V) where
  take p := (q.take p,read V p.1)
  put p := White.fill V (q.put p.1,p.2)
  measured := q.measured.prodMk ((continuous_read V).measurable.comp measurable_fst)
  restored := (White.measurable_fill V).comp ((q.restored.comp measurable_fst).prodMk measurable_snd)
  on p p' h h' := Prod.ext (q.on p p' (fun i hi => h i (Finset.mem_union_left V hi)) h')
    (funext fun i => h i (Finset.mem_union_right J i.property))
  spin p i hi := by
    by_cases h : i ∈ V
    · simp [White.fill,fillRegion,h,LayerBridge.Exterior.read]
    · simp only [White.fill,fillRegion,dite_eq_right h]
      exact q.spin p i ((Finset.mem_union.mp hi).resolve_right h)
  noise p i hi := q.noise p i hi

theorem Readout.independent {V : Finset Site} (hv : Disjoint J V) :
    White.base.map (q.add V).take = (White.base.map q.take).prod (reference 2 V) := by
  have hp := White.refresh_fill V
  have hr : MeasurePreserving q.take White.base (White.base.map q.take) := ⟨q.measured,rfl⟩
  have hk := hr.prod (MeasurePreserving.id (reference 2 V))
  have he : (q.add V).take ∘ White.fill V = Prod.map q.take id := by
    funext p
    refine Prod.ext (q.on (White.fill V p) p.1 ?_ (fun _ _ => rfl)) ?_
    · intro i hi
      simp [White.fill,fillRegion,Finset.disjoint_left.mp hv hi]
    · funext i
      simp [Readout.add,White.fill,fillRegion,LayerBridge.Exterior.read,i.property]
  have hh := Measure.map_map (μ := White.base.prod (reference 2 V))
    (q.add V).measured hp.measurable
  rw [hp.map_eq,he] at hh
  exact hh.trans hk.map_eq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Register
end
