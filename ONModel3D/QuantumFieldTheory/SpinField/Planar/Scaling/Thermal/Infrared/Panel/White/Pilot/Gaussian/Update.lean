module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot.Gaussian.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot.Gaussian.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy.Neighbor

/-! A score of clipped conditional means can be tested by the unconditioned
clip on disjoint heat baths. Each change from an uncapped conditional
mean is bounded by the marginal clipping error. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot.Gaussian

open MeasureTheory StatisticalMechanics LayerBridge.Surface Finset
open Energy
open Energy.Answer (Bit)
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Trim (clip)
open Equator.Window.Ramp.Budget.Trial

local notation "Ω" => SpinConfiguration 2

theorem update_clip_error {β : ℝ} {D : Finset Site} {ν : ProbabilityMeasure Ω}
    (hν : Updates β D ν) {f : Ω → ℝ} (hf : Continuous f) :
    (∫ σ, |update β D f σ - update β D (clip 1 ∘ f) σ| ∂ν.toMeasure) ≤
      ∫ σ, |f σ - clip 1 (f σ)| ∂ν.toMeasure := by
  let u := f - clip 1 ∘ f
  have hg := clip_lipschitz.continuous.comp hf
  have hu : Continuous u := hf.sub hg
  have hc (g : Ω → ℝ) (h : Continuous g) : Continuous (update β D g) :=
    (ProbabilityMeasure.continuous_integral_continuousMap (⟨_,h⟩ : C(Ω,ℝ))).comp
      (continuous_updateLaw 2 β D)
  have hi := (hc f hf).sub (hc (clip 1 ∘ f) hg)
  have hj := hc (fun σ => |u σ|) hu.abs
  have h := integral_mono (hi.abs.integrable_of_hasCompactSupport (μ := ν.toMeasure) (.of_compactSpace _))
    (hj.integrable_of_hasCompactSupport (.of_compactSpace _)) ?_
  · exact h.trans_eq (hν.integral
      (hu.abs.integrable_of_hasCompactSupport (.of_compactSpace _))).symm
  · intro σ
    change |update β D f σ - update β D (clip 1 ∘ f) σ| ≤ update β D (fun τ => |u τ|) σ
    unfold update
    erw [← integral_sub (hf.integrable_of_hasCompactSupport (.of_compactSpace _))
      (hg.integrable_of_hasCompactSupport (.of_compactSpace _))]
    exact abs_integral_le_integral_abs

private theorem update_probability {β : ℝ} {D : Finset Site} {v : Ω → Fin 2 → ℝ}
    (hv : ∀ i, Test (fun τ => v τ i) 1) (a : Bit) (σ : Ω) :
    update β D (fun τ => probability (v τ) a) σ =
      probability (fun i => update β D (fun τ => v τ i) σ) a := by
  have hi := (hv a.1).integrable (updateLaw β D σ).toMeasure
  unfold update probability
  rw [integral_div, integral_add (integrable_const _) (hi.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul]

private theorem probability_test_one {v : Ω → Fin 2 → ℝ}
    (hv : ∀ i, Test (fun σ => v σ i) 1) (y : Bit) :
    Test (fun σ => probability (v σ) y) 1 := by
  have h := probability_test hv y
  exact ⟨h.1,fun σ => (h.2 σ).trans (by norm_num)⟩

theorem score_update {ι : Type} [Fintype ι] [DecidableEq ι] {β : ℝ}
    {D : ι → Finset Site} {ν : ProbabilityMeasure Ω} {v : Ω → ι → Fin 2 → ℝ}
    {f : Ω → ℝ} {q : (ι → Bit) → ℝ}
    (hv : ∀ i j, Test (fun σ => v σ i j) 1) (hf : Test f 1)
    (hν : ∀ i, Updates β (D i) ν)
    (hbefore : ∀ i j, i ≠ j → ∀ k, DependsOn (fun σ => v σ j k) (D i : Set Site)ᶜ)
    (hafter : ∀ i j, i ≠ j → ∀ k, DependsOn (update β (D j) (fun σ => v σ j k))
      (D i : Set Site)ᶜ)
    (hfD : ∀ i, DependsOn f (D i : Set Site)ᶜ) :
    (∫ σ, f σ * score (v σ) q ∂ν.toMeasure) =
      ∫ σ, f σ * score (fun i k => update β (D i) (fun τ => v τ i k) σ) q ∂ν.toMeasure := by
  let v' (σ : Ω) (i : ι) (k : Fin 2) := update β (D i) (fun τ => v τ i k) σ
  have hv' (i : ι) (j : Fin 2) : Test (fun σ => v' σ i j) 1 := update_test β (D i) (hv i j)
  let P (a : ι → Bit) (σ : Ω) := ∏ i, probability (v σ i) (a i)
  let Q (a : ι → Bit) (σ : Ω) := ∏ i, probability (v' σ i) (a i)
  have int {u : Ω → ι → Fin 2 → ℝ} (hu : ∀ i j, Test (fun σ => u σ i j) 1)
      (a : ι → Bit) : Integrable (fun σ => f σ * ((∏ i, probability (u σ i) (a i)) * q a))
        ν.toMeasure := by
    have hp := Energy.Deletion.product_test (fun i => probability_test_one (hu i) (a i)) Finset.univ
    have hq' : Test (fun _ : Ω => q a) |q a| := ⟨measurable_const,fun _ => le_rfl⟩
    exact (hf.mul (hp.mul hq')).integrable _
  have he (a : ι → Bit) : (∫ σ, P a σ * f σ ∂ν.toMeasure) = ∫ σ, Q a σ * f σ ∂ν.toMeasure := by
    have hafter' (i j : ι) (h : i ≠ j) :
        DependsOn (update β (D j) (fun σ => probability (v σ j) (a j))) (D i : Set Site)ᶜ := by
      intro σ τ he
      rw [update_probability (hv j) (a j), update_probability (hv j) (a j)]
      exact congrArg (fun z => (1+Relay.sign (a j).2*z)/4) (hafter i j h (a j).1 he)
    have hl := Energy.Neighbor.integral_product (D := D)
      (x := fun i σ => probability (v σ i) (a i)) Finset.univ
      (fun i => probability_test_one (hv i) (a i)) (fun i _ => stable (hν i))
      (fun i _ j _ h σ τ he => congrArg (fun z => (1+Relay.sign (a j).2*z)/4)
        (hbefore i j h (a j).1 he)) (fun i _ j _ h => hafter' i j h) hf (fun i _ => hfD i)
    simpa only [P, Q, v', update_probability (hv _)] using hl
  simp only [score, Finset.mul_sum]
  erw [integral_finsetSum _ (fun a _ => int hv a), integral_finsetSum _ (fun a _ => int hv' a)]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  simp only [← mul_assoc, mul_comm (f _) (∏ i, probability _ _), integral_mul_const]
  exact congrArg (· * q a) (he a)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot.Gaussian
