module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot.Gaussian.Variance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot.Gaussian.Clip
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Read a clipped magnetic answer directly from the same white table
that contains all of the trial windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot.Gaussian

open MeasureTheory StatisticalMechanics PhaseDiagram
open Equator.Window.Ramp.Budget.Trial.Relay (reading offset continuous_reading)
open Equator.Window.Ramp.Budget.Plan.Scale (leg)
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Trim (clip clip_bound)
open Stress.Fixed.Gap.Report (Test)
open Report.White.Predict (Coord noisy measurable_noisy)
open NonGaussian (boxSum)
open scoped Real

variable {F U : Finset Site}

/-- A probability mean in the unit interval obtained from the noisy coordinate. -/
def clipped (X s : ℝ) (hF : F ⊆ U) (a θ : ℝ) (i : Fin 2)
    (z : Report.Gaussian.Table (Coord (Belt.table s U))) : ℝ :=
  clip 1 (θ * estimate X s hF a i z)

theorem clipped_test (X s : ℝ) (hF : F ⊆ U) (a θ : ℝ) (i : Fin 2) :
    Test (clipped X s hF a θ i) 1 :=
  ⟨(clip_lipschitz.continuous.comp (continuous_const.mul
    (continuous_estimate X s hF a i))).measurable, fun _ => clip_bound zero_le_one _⟩

theorem replacement_error (ht : Current.BoundedTwist) (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (b : Length.Band) (o : Site) (l R : ℕ), 1 ≤ l → l ≤ R →
      (R:ℝ)*m b ≤ 1 → ∀ (s : ℝ), 0 < s → ∀ (U : Finset Site) (hU : offset o l ⊆ U)
      (θ : ℝ), 0 ≤ θ → ∀ i : Fin 2,
      let ν := XY.freeState b
      let W := Belt.table s U
      let X := boxSum ν R
      let a := 1 / leg ν l
      let ρ := Report.Gaussian.law (Coord W)
      (∫ p, |clipped X s hU a θ i (noisy X W p) - θ * reading (offset o l) a p.1 i|
        ∂ν.toMeasure.prod ρ) ≤ θ * √(C * ((R:ℝ)/l)^3 / s) + C * θ^(2*k) := by
  obtain ⟨A,hA,hnoise⟩ := variance ht
  obtain ⟨B,_,hclip⟩ := clip_moment ht k hk
  let C := max A B
  refine ⟨C,hA.trans (le_max_left ..),?_⟩
  intro b o l R hl hlR hm s hs U hU θ hθ i ν W X a ρ
  let σL := ν.toMeasure
  let T := Report.Gaussian.Table (Coord W)
  let Ω := SpinConfiguration 2
  let μ := σL.prod ρ
  let e := estimate X s hU a i
  let f (σ : Ω) := θ * reading (offset o l) a σ i
  let q (p : Ω × T) := |clipped X s hU a θ i (noisy X W p) - f p.1|
  let x (z : T) := θ * |e z|
  let y (σ : Ω) := |f σ - clip 1 (f σ)|
  have hX := (Length.Return.Active.band b).boxSum_pos R
  have hlm := Length.window_mono (Length.in_band b.property) hlR hm
  have hf : Continuous f := continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
    (continuous_reading (offset o l) a))
  have he : Continuous e := continuous_estimate X s hU a i
  have hy := (hf.sub (clip_lipschitz.continuous.comp hf)).abs.integrable_of_hasCompactSupport
    (μ := σL) (.of_compactSpace _)
  obtain ⟨h₂,hprice⟩ := hnoise b o l R hl hlR hm s hs U hU i
  have hx : Integrable x ρ :=
    ((((memLp_two_iff_integrable_sq he.aestronglyMeasurable).mpr h₂).integrable
      (by norm_num)).abs.const_mul θ)
  have hp₁ : MeasurePreserving Prod.fst μ σL := measurePreserving_fst
  have hp₂ : MeasurePreserving Prod.snd μ ρ := measurePreserving_snd
  have hix : Integrable (fun p : Ω × T => x p.2) μ := hp₂.integrable_comp_of_integrable hx
  have hiy : Integrable (fun p : Ω × T => y p.1) μ := hp₁.integrable_comp_of_integrable hy
  have hq : Measurable q := (((clipped_test X s hU a θ i).1.comp
    (measurable_noisy X W)).sub (hf.measurable.comp measurable_fst)).abs
  have hpoint (p : Ω × T) : q p ≤ x p.2 + y p.1 := by
    have hd := clip_lipschitz.dist_le_mul (θ * (reading (offset o l) a p.1 i + e p.2))
      (f p.1)
    have hd' : |clip 1 (θ * (reading (offset o l) a p.1 i + e p.2)) - clip 1 (f p.1)| ≤ x p.2 := by
      have heq : θ * (reading (offset o l) a p.1 i + e p.2) - f p.1 = θ * e p.2 := by
        dsimp only [f]
        ring
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul, heq, abs_mul, abs_of_nonneg hθ, x] using hd
    dsimp only [q, clipped]
    rw [estimate_noisy hX hs hU a i p.1 p.2]
    refine (abs_sub_le _ (clip 1 (f p.1)) _).trans (add_le_add hd' ?_)
    dsimp only [y]
    rw [abs_sub_comm]
  have hq' : Integrable q μ := (hix.add hiy).mono' hq.aestronglyMeasurable (ae_of_all _ fun p => by
    rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
    exact hpoint p)
  have hnoise' : (∫ z, x z ∂ρ) ≤ θ * √(C * ((R:ℝ)/l)^3/s) := by
    change (∫ z, θ * |e z| ∂ρ) ≤ _
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left (mean_noise hU a i h₂ (hprice.trans ?_)) hθ
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)) hs.le
  have hclip' : (∫ σ, y σ ∂σL) ≤ C * θ^(2*k) :=
    (hclip b o l θ i hl hlm hθ).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg hθ _))
  have h₁ : (∫ p, x p.2 ∂μ) = ∫ z, x z ∂ρ := by
    have hmap := integral_map (μ := μ) hp₂.measurable.aemeasurable
      ((continuous_const.mul he.abs).aestronglyMeasurable :
        AEStronglyMeasurable x (μ.map Prod.snd))
    rw [hp₂.map_eq] at hmap
    exact hmap.symm
  have h₂' : (∫ p, y p.1 ∂μ) = ∫ σ, y σ ∂σL := by
    have hmap := integral_map (μ := μ) hp₁.measurable.aemeasurable
      ((hf.sub (clip_lipschitz.continuous.comp hf)).abs.aestronglyMeasurable :
        AEStronglyMeasurable y (μ.map Prod.fst))
    rw [hp₁.map_eq] at hmap
    exact hmap.symm
  refine (integral_mono hq' (hix.add hiy) hpoint).trans ?_
  change (∫ p : Ω × T, x p.2 + y p.1 ∂μ) ≤ _
  rw [integral_add hix hiy, h₁, h₂']
  exact add_le_add hnoise' hclip'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot.Gaussian
end
