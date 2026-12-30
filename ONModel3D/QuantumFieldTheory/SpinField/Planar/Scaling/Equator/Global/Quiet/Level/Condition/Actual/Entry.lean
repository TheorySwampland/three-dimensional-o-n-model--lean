module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Actual.Half

/-! Cylinder coefficients of a normalized finite preparation are
ordinary zero-field expectations. The denominator involves the
joint upper and lower source. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Actual

open MeasureTheory Finset StatisticalMechanics
open LayerBridge.Exterior (read continuous_read)
open Equator.Prior.Volume (Config Weight haar mean integral_mean_mul_of integrable cube cube_fits
  reflect mem_layer)
open Equator.Prior (flat)
open Equator.Plane (Bit layer sample)
open Equator.Plane.Bridge (Row hit measurable_hit agree area)
open Amplitude (Mirror upper normal normal_pos continuous_upper)

variable {n : ℕ} {s : Finset Bit} (u : Mirror n)

theorem cube_test {F : Config → ℝ} (hf : Measurable F) (hd : DependsOn F (box n : Set Site)) :
    (∫ σ, F σ ∂(sample n).toMeasure) = (cube n).expect F := by
  let G := fun η => F (fillRegion (box n) PhaseDiagram.XY.aligned η)
  have hg : Measurable G := hf.comp (continuous_fill (box n) PhaseDiagram.XY.aligned).measurable
  have he : (fun σ => G (read (box n) σ)) = F :=
    funext fun σ => hd fun _ hi => dite_eq_left hi
  have hr := (continuous_read (N := 2) (box n)).measurable
  have h (ν : ProbabilityMeasure Config) :
      (∫ σ, F σ ∂ν.toMeasure) = ∫ η, G η ∂ν.toMeasure.map (read (box n)) := by
    rw [integral_map hr.aemeasurable hg.aestronglyMeasurable,he]
  rw [← Moment.average,h,h,(cube_fits (Subset.refl _)).marginal,
    (Turn.ensemble_fits (cube n) (box n)).marginal]

theorem hit_mean {F : Config → ℝ} (hf : Continuous F) (x : Row s)
    (hx : area s ⊆ flat (layer n)) :
    (∫ σ in hit x, mean (flat (layer n)) F σ ∂haar) = ∫ σ in hit x, F σ ∂haar := by
  let G := (hit x).indicator fun _ => (1:ℝ)
  have hG : DependsOn G (flat (layer n) : Set Site) := by
    intro σ τ h
    have he : σ ∈ hit x ↔ τ ∈ hit x := agree (fun _ hi => h _ (hx hi)) x
    unfold G
    by_cases hσ : σ ∈ hit x
    · rw [Set.indicator_of_mem hσ,Set.indicator_of_mem (he.mp hσ)]
    rw [Set.indicator_of_notMem hσ,Set.indicator_of_notMem (mt he.mpr hσ)]
  have hh (f : Config → ℝ) : (fun σ => f σ * G σ) = (hit x).indicator f := by
    funext σ
    by_cases hs : σ ∈ hit x <;> simp [G,hs]
  have h := integral_mean_mul_of (f := F) (g := G)
    (by rw [hh]; exact (integrable hf haar).indicator (measurable_hit x)) hG
  rwa [hh,hh,integral_indicator (measurable_hit x),integral_indicator (measurable_hit x)] at h

theorem coefficient (x : Row s) (hx : area s ⊆ flat (layer n)) :
    (∫ σ in hit x, overlap u (blank n) σ ∂haar) =
      (∫ σ in hit x, Real.exp (half u σ) ∂(sample n).toMeasure) /
      √(∫ σ, Real.exp (half u σ + half u (reflect σ)) ∂(sample n).toMeasure) := by
  have hp := normal_pos u
  have hz := normal_pos (blank n)
  have hc : Continuous fun σ => upper u σ * upper (blank n) (reflect σ) :=
    (continuous_upper _).mul ((continuous_upper _).comp Equator.Prior.Volume.continuous_reflect)
  have ht := hit_mean hc x hx
  simp only [mean_cross] at ht
  rw [ht,full_integral,Real.sqrt_sq (div_pos hp hz).le,div_eq_mul_inv,inv_div,mul_comm _ (normal _ / _)]
  have hd : DependsOn ((hit x).indicator fun σ => Real.exp (half u σ)) (box n : Set Site) := by
    intro σ τ h
    have he : σ ∈ hit x ↔ τ ∈ hit x := agree (fun _ hi => h _ (mem_layer.mp (hx hi)).1) x
    by_cases hσ : σ ∈ hit x
    · rw [Set.indicator_of_mem hσ,Set.indicator_of_mem (he.mp hσ),half_local u h]
    rw [Set.indicator_of_notMem hσ,Set.indicator_of_notMem (mt he.mpr hσ)]
  rw [← integral_indicator (μ := (sample n).toMeasure) (measurable_hit x),cube_test
    ((continuous_half u).rexp.measurable.indicator (measurable_hit x)) hd,Weight.expect]
  have he : (fun σ => (hit x).indicator (fun τ => Real.exp (half u τ)) σ * (cube n).f σ) =
      (hit x).indicator (fun σ => Real.exp (half u σ) * (cube n).f σ) := by
    funext σ
    by_cases h : σ ∈ hit x <;> simp [h]
  rw [he,integral_indicator (measurable_hit x),← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [upper_ratio u,blank_product,mul_assoc,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Actual
