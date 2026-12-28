module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Layer.Definition
public import ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Density
import all ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Record
import ONModel3D.StatisticalMechanics.PhaseDiagram.Influence
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Wall

/-! # Entropy of the boundary observation

For a subbox of the strict interior, the likelihood ratio of the
resampling coupling depends on the old configuration only through its
outer wall. The wall observation therefore retains its full divergence.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Layer

open Critical NonGaussian MeasureTheory Filter StatisticalMechanics
open StatisticalMechanics.LayerBridge LayerBridge.Exterior
open scoped ENNReal Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r t : ℕ}

namespace Information

theorem continuous_record (t : ℕ) : Continuous (record t) :=
  continuous_read _

theorem record_exterior (t : ℕ) :
    DependsOn (record t) (box (t-1) : Set Site)ᶜ := by
  intro σ τ h
  funext i
  exact h i.val (Finset.mem_sdiff.mp i.property).2

theorem conditional_local (h : r < t) (η : Pattern 2 (box r)) :
    DependsOn (fun σ => conditionalDensity betaChi (box r) σ η) (box t : Set Site) := by
  intro σ τ he
  have hh : ∀ i ∈ neighborhood (box r), σ i = τ i := fun i hi =>
    he i (Cut.box_subset h (Activation.neighborhood_box r hi))
  have hw := funext (PhaseDiagram.weight_eq_of_neighborhood hh betaChi)
  simp only [conditionalDensity, hw]

theorem window_wall (h : r < t) (η : Pattern 2 (box r)) :
    DependsOn (fun σ => windowDensity 2 (box r)
      (betaChi, updateLaw betaChi (box (t-1)) σ) η) (cubeWall t : Set Site) := by
  have hc : Continuous (fun σ => conditionalDensity betaChi (box r) σ η) :=
    (continuous_conditionalDensity 2 (box r)).comp
      ((continuous_const.prodMk continuous_id).prodMk continuous_const)
  exact wall_dependsOn (by omega) hc.measurable (conditional_local h η)

def likelihood (ν : ProbabilityMeasure (SpinConfiguration 2)) (r t : ℕ)
    (τ : SpinConfiguration 2) (p : Pattern 2 (cubeWall t) × Pattern 2 (box r)) : ℝ :=
  ratio betaChi (box (t-1)) (box r) ν (fillRegion (cubeWall t) τ p.1, p.2)

theorem continuous_likelihood (ν : ProbabilityMeasure (SpinConfiguration 2)) (r t : ℕ)
    (τ : SpinConfiguration 2) : Continuous (likelihood ν r t τ) :=
  (continuous_ratio _ _ _ _).comp (((continuous_fill _ _).comp continuous_fst).prodMk continuous_snd)

theorem likelihood_record (ν : ProbabilityMeasure (SpinConfiguration 2)) (h : r < t)
    (τ σ : SpinConfiguration 2) (η : Pattern 2 (box r)) :
    likelihood ν r t τ (record t σ, η) = ratio betaChi (box (t-1)) (box r) ν (σ, η) := by
  refine congrArg (· / windowDensity 2 (box r) (betaChi, ν) η) (window_wall h η ?_)
  intro x hx
  simp [fillRegion, record, Exterior.read, show x ∈ cubeWall t from hx]

/-- The actual wall-window law has a strictly positive continuous
density against the product of its marginals. -/
theorem wall_density (hν : IsFreeBoundaryState betaChi ν) (h : r < t)
    (τ : SpinConfiguration 2) :
    ν.toMeasure.map (fun σ => (record t σ, Exterior.read (box r) σ)) =
      ((ν.toMeasure.map (record t)).prod (ν.toMeasure.map (Exterior.read (box r)))).withDensity
        (fun z => ENNReal.ofReal (likelihood ν r t τ z)) := by
  have ho := (continuous_record t).measurable
  have hg := free_isGibbs hν
  have hu := (gibbs_iff_specification betaChi ν).mp hg (box (t-1))
  have hr : box r ⊆ box (t-1) := Cut.box_subset (by omega)
  have he : (independent (box r) ν).map (Prod.map (record t) id) =
      (ν.toMeasure.map (record t)).prod (ν.toMeasure.map (Exterior.read (box r))) := by
    rw [independent, ← Measure.map_prod_map _ _ ho measurable_id, Measure.map_id]
  rw [← map_record (box r) hu ho (record_exterior t),
    joint_density (resamplesWindow_of_gibbs hg _) hr, ← he]
  have hm : Measurable (Prod.map (record t) (id : Pattern 2 (box r) → _)) :=
    ho.prodMap measurable_id
  ext S hS
  rw [Measure.map_apply hm hS, withDensity_apply _ (hm hS), withDensity_apply _ hS,
    setLIntegral_map hS (continuous_likelihood ν r t τ).measurable.ennreal_ofReal hm]
  exact lintegral_congr fun z => congrArg ENNReal.ofReal (likelihood_record ν h τ z.1 z.2).symm

private theorem klDiv_toReal {X : Type*} [MeasurableSpace X] {P Q : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {f : X → ℝ}
    (hc : Measurable f) (hp : ∀ x, 0 < f x)
    (he : P = Q.withDensity (fun x => ENNReal.ofReal (f x))) :
    (InformationTheory.klDiv P Q).toReal = ∫ x, Real.log (f x) ∂P := by
  have hac : P ≪ Q := he.symm ▸ withDensity_absolutelyContinuous _ _
  have hr : P.rnDeriv Q =ᵐ[Q] fun x => ENNReal.ofReal (f x) := by
    rw [he]
    exact Measure.rnDeriv_withDensity Q hc.ennreal_ofReal
  rw [InformationTheory.toReal_klDiv_of_measure_eq hac (by simp)]
  apply integral_congr_ae
  filter_upwards [hac.ae_eq hr] with x hx
  rw [llr, hx, ENNReal.toReal_ofReal (hp x).le]

theorem info_integral (hν : IsFreeBoundaryState betaChi ν) (h : r < t) :
    info r t ν ≠ ⊤ ∧ (info r t ν).toReal = ∫ σ,
      Real.log (ratio betaChi (box (t-1)) (box r) ν (σ, Exterior.read (box r) σ))
      ∂ν.toMeasure := by
  obtain ⟨τ⟩ := nonempty_of_isProbabilityMeasure ν.toMeasure
  have hc := continuous_likelihood ν r t τ
  have hp : ∀ p, 0 < likelihood ν r t τ p := fun _ => ratio_pos _ _ _ _ _
  have hm := (continuous_record t).measurable.prodMk
    (continuous_read (N := 2) (box r)).measurable
  have : IsProbabilityMeasure (ν.toMeasure.map (record t)) :=
    (Measure.isProbabilityMeasure_map_iff (continuous_record t).measurable.aemeasurable).mpr
      inferInstance
  have : IsProbabilityMeasure
      (ν.toMeasure.map (fun σ => (record t σ, Exterior.read (box r) σ))) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  rw [info, information]
  constructor
  · rw [klDiv_eq_log hc hp (wall_density hν h τ)]
    exact ENNReal.ofReal_ne_top
  rw [klDiv_toReal hc.measurable hp (wall_density hν h τ),
    integral_map hm.aemeasurable (hc.log fun p => (hp p).ne').aestronglyMeasurable]
  simp only [likelihood_record ν h τ]

end Information

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Layer
end
