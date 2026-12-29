module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match.Channel
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.FreeVolume
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Charge
import Mathlib.Tactic.Ring

/-! Reset the auxiliary spins after conditioning. The resulting law is the
posterior of the genuine annulus, including the zero exterior convention. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match

open Filter MeasureTheory NonGaussian StatisticalMechanics PhaseDiagram
open QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open scoped Topology InnerProductSpace

open Root
open Stress.Fixed.Gap.Report (holeWeight holeWeight_pos holeWeight_support Test)
open Posterior
open StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)

local notation "Config" => SpinConfiguration 2

def reset (D : Finset Site) (σ : Config) :=
  fillRegion D (exterior 0) (read D σ)

theorem reset_measurable (D : Finset Site) : Measurable (reset D) :=
  (continuous_fill D (exterior 0)).measurable.comp (continuous_read D).measurable

theorem reset_inside {D : Finset Site} (σ : Config) (x : Site) (hx : x ∈ D) :
    reset D σ x = σ x := by
  simp only [reset,fillRegion,dite_eq_left hx]
  rfl

theorem reset_read {A D : Finset Site} (h : A ⊆ D) (σ : Config) :
    read A (reset D σ) = read A σ :=
  funext fun x => reset_inside σ x (h x.property)

private theorem reset_fill (D : Finset Site) (η : Pattern 2 D) :
    reset D (fillRegion D (exterior 0) η) = fillRegion D (exterior 0) η := by
  funext x
  by_cases hx : x ∈ D
  · exact reset_inside _ _ hx
  simp only [reset,fillRegion,dite_eq_right hx]

variable {Λ H : Finset Site} {I : Type} [Fintype I] {S : I × Fin 2 → Observable}

private theorem weighted_reset (hi : neighborhood H ⊆ Λ) (hm : ∀ i, Measurable (S i))
    (hs : ∀ i, DependsOn (S i) (↑(Λ \ H) : Set Site))
    (y : I × Fin 2 → ℝ) {f : Observable} (hf : IsBoundedObservable f) :
    (∫ σ, f (reset (Λ \ H) σ) * likelihood (extended H S) (fixed H y) σ
      ∂(Gap.Report.freeLaw Λ).toMeasure) =
      (charge H * ∫ σ, holeWeight H σ ∂(Gap.Report.freeLaw Λ).toMeasure) *
        ∫ σ, f σ * likelihood S y σ ∂(Gap.Report.freeLaw (Λ \ H)).toMeasure := by
  let D := Λ \ H
  have hg : IsBoundedObservable (f ∘ reset D) := by
    obtain ⟨B,hB⟩ := hf.2
    exact ⟨hf.1.comp (reset_measurable D),B,fun σ => hB _⟩
  have ht := hg.mul (likelihood_bounded S hm y)
  have hd : DependsOn (fun σ => f (reset D σ) * likelihood S y σ) (D : Set Site) := by
    intro σ τ he
    have hr : reset D σ = reset D τ :=
      congrArg (fillRegion D (exterior 0)) (show read D σ = read D τ from funext fun i =>
        he i i.property)
    simp only [hr,likelihood,fun i => hs i he]
  have hl : (∫ σ, (f ∘ reset D) σ * likelihood S y σ ∂(Gap.Report.freeLaw D).toMeasure) =
      ∫ σ, f σ * likelihood S y σ ∂(Gap.Report.freeLaw D).toMeasure := by
    rw [Gap.Report.integral_freeLaw _ ht.1,
      Gap.Report.integral_freeLaw _ (hf.mul (likelihood_bounded S hm y)).1]
    simp only [Function.comp_apply,reset_fill]
  have hi' := Gap.Report.integral_holeWeight hi ht hd
  rw [hl] at hi'
  calc
    _ = charge H * (∫ σ, ((f ∘ reset D) σ * likelihood S y σ) * holeWeight H σ
        ∂(Gap.Report.freeLaw Λ).toMeasure) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun σ => ?_)
      dsimp only [Function.comp_apply,D]
      rw [extended_likelihood]
      ring
    _ = _ := by rw [hi',mul_assoc]

theorem posterior_reset (hi : neighborhood H ⊆ Λ) (hm : ∀ i, Measurable (S i))
    (hs : ∀ i, DependsOn (S i) (↑(Λ \ H) : Set Site)) (y : I × Fin 2 → ℝ) :
    (Heat.post (Gap.Report.freeLaw Λ).toMeasure (table (extended H S)) 1 (fixed H y)).map
      (reset (Λ \ H)) =
      Heat.post (XY.freeLaw betaChi (Λ \ H)).toMeasure (table S) 1 y := by
  rw [XY.freeLaw, ContactGrid.aligned_exterior]
  have h := extended_measurable H S hm
  have hext := Heat.probability_post (Gap.Report.freeLaw Λ).toMeasure
    (measurable_table h) one_pos (fixed H y)
  have hbase := Heat.probability_post (Gap.Report.freeLaw (Λ \ H)).toMeasure
    (measurable_table hm) one_pos y
  change _ = Heat.post (Gap.Report.freeLaw (Λ \ H)).toMeasure (table S) 1 y
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map_of_stronglyMeasurable (reset_measurable _) f.continuous.measurable.stronglyMeasurable,
    ← posterior_eq_integral _ h,← posterior_eq_integral _ hm,posterior,posterior]
  have hn := weighted_reset hi hm hs y (f := fun _ => 1)
    ⟨measurable_const,1,fun _ => abs_one.le⟩
  simp only [one_mul] at hn
  rw [weighted_reset hi hm hs y (IsBoundedObservable.of_continuous f.continuous),hn,
    mul_div_mul_left _ _ (mul_pos (charge_pos H) (Gap.Report.integral_holeWeight_pos _ _)).ne']

theorem reset_gap {D A B : Finset Site} (hA : A ⊆ D) (hB : B ⊆ D)
    (μ : Measure Config) :
    Height.Endpoint.gap (μ.map (reset D)) A B = Height.Endpoint.gap μ A B := by
  have ha := (continuous_read (N := 2) A).measurable
  have hb := (continuous_read (N := 2) B).measurable
  unfold Height.Endpoint.gap Height.Endpoint.jointSpins Height.Endpoint.separateSpins
  rw [Measure.map_map (ha.prodMk hb) (reset_measurable D),
    Measure.map_map ha (reset_measurable D),Measure.map_map hb (reset_measurable D)]
  simp only [Function.comp_def,reset_read hA,reset_read hB]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match
end
