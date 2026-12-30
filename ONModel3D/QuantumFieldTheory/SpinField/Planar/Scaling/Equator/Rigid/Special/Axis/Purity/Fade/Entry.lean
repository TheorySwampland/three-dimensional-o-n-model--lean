module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Assembly.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Wall

/-! In a finite free cube, the expected weight of a digit matrix unit is
bounded by the product of the square roots of its row probabilities. The
bound follows by reflection positivity on a single event of the plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Fade

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane
open Equator.Plane (Bit data sample block)
open Equator.Plane.Bridge (Config Row area hit)
open Recovery.Plane.Sheet.Mirror
open Stress.Fixed (IsBoundedObservable Observable prediction)
open Stress.Fixed.Construction (freeCube prediction_le_integral freeCube_interior)
open Equator.Plane.Bridge (pair positive sideFactor_pair sideFactor_pos sideFactor_depends
  sample_reflects flip_eq rotated measurable_hit observed_hit agree)
open CenterPlane
open LayerBridge.Surface (Updates updates_iff)
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {s : Finset Bit} {x y : Row s} (B : Gate x y)

/-- Real weight of the matrix unit with outgoing row x and incoming row y. -/
def entry (σ : Config) : ℝ :=
  (hit x).indicator (fun ω => B.factor (reflection 0 0 ω)) σ

theorem entry_complex (σ : Config) : (entry B σ : ℂ) = Block.value B σ := by
  by_cases h : σ ∈ hit x <;> simp [entry,Block.value,h]

theorem entry_nonneg (σ : Config) : 0 ≤ entry B σ := by
  unfold entry
  by_cases h : σ ∈ hit x
  · rw [Set.indicator_of_mem h]
    exact (sideFactor_pos s B.rot _).le
  rw [Set.indicator_of_notMem h]

theorem entry_bounded : IsBoundedObservable (entry B) := by
  have he : entry B = fun σ => (Block.value B σ).re := by
    funext σ
    rw [← entry_complex,Complex.ofReal_re]
  rw [he]
  obtain ⟨C,hC⟩ := Block.value_bound B
  exact ⟨((Block.value_measurable B).mono (observed_le 2 _) le_rfl).re,C,
    fun σ => (Complex.abs_re_le_norm _).trans (hC σ)⟩

theorem entry_support : DependsOn (entry B) (neighborhood (area s) : Set Site) := by
  intro σ τ h
  have he := agree (fun i hi => h i (subset_neighborhood _ hi)) x
  have hF : B.factor (reflection 0 0 σ) = B.factor (reflection 0 0 τ) :=
    Support.reflected_factor s B.rot fun i hi => h i hi.1
  unfold entry
  by_cases hx : σ ∈ hit x
  · rw [Set.indicator_of_mem hx,Set.indicator_of_mem (he.mp hx),hF]
  rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem (mt he.mpr hx)]

private theorem entry_mass {μ : ProbabilityMeasure Config} (h : Updates betaChi (area s) μ) :
    (∫ σ in hit x, pair B.factor σ ∂μ.toMeasure) = μ.toMeasure.real (hit y) := by
  let P := (hit y).indicator (fun _ => (1:ℝ))
  have hp : Measurable P := measurable_const.indicator (measurable_hit y)
  have hu : (∫ σ, P σ ∂μ.toMeasure) =
      ∫ σ, P (B.change σ) * changeWeight betaChi (area s) B.rot σ ∂μ.toMeasure := by
    refine Eq.trans ?_ (integral_reweight (μ := μ.toMeasure)
      (fun σ => (changeWeight_pos betaChi (area s) B.rot σ).le) (fun σ => P (B.change σ)))
    rw [Gate.change,← integral_map (continuous_turn _ _).aemeasurable hp.aestronglyMeasurable,rotated h]
  have hv : (∫ σ, P σ ∂μ.toMeasure) = μ.toMeasure.real (hit y) := by
    unfold P
    rw [integral_indicator (measurable_hit y),setIntegral_const,
      smul_eq_mul,mul_one]
  rw [← hv,hu,← integral_indicator (measurable_hit x)]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only [P]
  by_cases hx : σ ∈ hit x
  · rw [Set.indicator_of_mem ((B.hit_change σ).mpr hx),Set.indicator_of_mem hx,one_mul,
      Gate.factor,sideFactor_pair]
  rw [Set.indicator_of_notMem (mt (B.hit_change σ).mp hx),Set.indicator_of_notMem hx,zero_mul]

theorem free_sample (r : ℕ) : freeCube r = sample (4*r) := by
  rw [freeCube,sample,PhaseDiagram.XY.freeLaw,Stress.Fixed.Construction.ContactGrid.aligned_exterior]

private theorem entry_reflect (n : ℕ) :
    (∫ σ, entry B σ ∂(sample n).toMeasure) = ∫ σ in hit x, B.factor σ ∂(sample n).toMeasure := by
  have hp : MeasurePreserving (reflection 0 0) (sample n).toMeasure (sample n).toMeasure := by
    have he : reflection 0 0 = CenterPlane.flip 0 := funext flip_eq
    rw [he]
    exact sample_reflects n
  let f := (hit x).indicator B.factor
  have hm : Measurable f := B.continuous_factor.measurable.indicator (measurable_hit x)
  have hi := integral_map (μ := (sample n).toMeasure) hp.measurable.aemeasurable hm.aestronglyMeasurable
  rw [hp.map_eq] at hi
  rw [← integral_indicator (measurable_hit x)]
  refine Eq.trans ?_ hi.symm
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only [entry,f]
  by_cases h : σ ∈ hit x
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem ((Block.mirror_hit _ _).mpr h)]
  rw [Set.indicator_of_notMem h,Set.indicator_of_notMem (mt (Block.mirror_hit _ _).mp h)]

theorem entry_bound {r : ℕ} (hr : 0 < r) (hs : neighborhood (area s) ⊆ box r) :
    (∫ σ, entry B σ ∂(freeCube r).toMeasure) ≤
      Real.sqrt ((freeCube r).toMeasure.real (hit x)) * Real.sqrt ((freeCube r).toMeasure.real (hit y)) := by
  have hu : Updates betaChi (area s) (freeCube r) :=
    updates_iff.mpr (integral_resample_of_interior betaChi
      (hs.trans (Critical.Cut.box_subset (by omega))) 0 (Stress.Fixed.exterior 0))
  rw [← entry_mass B hu,free_sample,entry_reflect]
  exact positive _ B.continuous_factor (sideFactor_depends _ _) (observed_hit x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Fade
end
