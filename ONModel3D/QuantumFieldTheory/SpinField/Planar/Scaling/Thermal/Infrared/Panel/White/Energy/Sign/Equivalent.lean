module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy.Answer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy.Update

/-! Resampling the magnetic coordinate inside a box leaves the benefit
unchanged for an exterior probe and exterior angle record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy.Sign

open MeasureTheory StatisticalMechanics
open Stress.Fixed.Gap.Report (Test)
open Equator.Window.Ramp.Budget.Trial
local notation "Ω" => SpinConfiguration 2

variable {β θ : ℝ} {D : Finset Site} {m m' : Ω → Fin 2 → ℝ}

private theorem update_density
    (hmean : m = fun σ i => update β D (fun τ => m' τ i) σ)
    (hm' : ∀ i, Test (fun σ => θ * m' σ i) 1)
    (y : Answer.Bit) (σ : Ω) :
    update β D (Answer.density m' θ y) σ = Answer.density m θ y σ := by
  have hi := (hm' y.1).integrable (updateLaw β D σ).toMeasure
  unfold update Answer.density
  rw [integral_div, integral_add (integrable_const _) (hi.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul, hmean]
  rfl

private theorem utility_eq_update (μ : Measure Ω) [IsFiniteMeasure μ]
    (hmean : m = fun σ i => update β D (fun τ => m' τ i) σ) (hu : Stable β D μ)
    {f q : Ω → ℝ} {B : ℝ} (hf : Test f 1) (hq : Test q B)
    (hF : DependsOn f (D : Set Site)ᶜ) (hQ : DependsOn q (D : Set Site)ᶜ)
    (hm : ∀ i, Test (fun σ => θ * m σ i) 1) (hm' : ∀ i, Test (fun σ => θ * m' σ i) 1)
    (y : Answer.Bit) :
    utility (Answer.weight μ m θ y) f q = utility (Answer.weight μ m' θ y) f q := by
  have hpair {k : Ω → ℝ} {A : ℝ} (hk : Test k A) (hK : DependsOn k (D : Set Site)ᶜ) :
      (∫ σ, k σ ∂Answer.weight μ m θ y) = ∫ σ, k σ ∂Answer.weight μ m' θ y := by
    rw [Answer.integral_weight μ hm, Answer.integral_weight μ hm']
    simp only [mul_comm (Answer.density m θ y _), mul_comm (Answer.density m' θ y _)]
    simpa only [update_density hmean hm' y] using (hu.pair hk hK (Answer.density_test hm' y)).symm
  have hmul : DependsOn (fun σ => f σ * q σ) (D : Set Site)ᶜ := by
    intro σ τ h
    exact congrArg₂ (· * ·) (hF h) (hQ h)
  have hsq : DependsOn (fun σ => q σ * q σ) (D : Set Site)ᶜ := by
    intro σ τ h
    exact congrArg₂ (· * ·) (hQ h) (hQ h)
  rw [utility_expand _ hf hq, utility_expand _ hf hq,
    hpair (hf.mul hq) hmul, hpair (hq.mul hq) hsq]

theorem benefit_eq_update (μ : Measure Ω) [IsFiniteMeasure μ] (L : Finset Site)
    {f : Ω → ℝ} (hmean : m = fun σ i => update β D (fun τ => m' τ i) σ)
    (hu : Stable β D μ) (hf : Test f 1) (hF : DependsOn f (D : Set Site)ᶜ)
    (hL : Disjoint L D)
    (hm : ∀ i, Test (fun σ => θ * m σ i) 1) (hm' : ∀ i, Test (fun σ => θ * m' σ i) 1)
    (y : Answer.Bit) :
    benefit (Answer.weight μ m θ y) L f = benefit (Answer.weight μ m' θ y) L f := by
  have hLD : (L : Set Site) ⊆ (D : Set Site)ᶜ :=
    fun _ hi => Finset.disjoint_left.mp hL hi
  let ν := Answer.weight μ m θ y
  let ν' := Answer.weight μ m' θ y
  have hutil (q : Ω → ℝ) (hq : Test q 1) (hQ : DependsOn q (L : Set Site)) :
      utility ν f q = utility ν' f q :=
    utility_eq_update μ hmean hu hf hq hF (hQ.mono hLD) hm hm' y
  change benefit ν L f = benefit ν' L f
  apply le_antisymm
  · rw [← utility_self ν L hf, hutil _ (predict_test ν L hf) (predict_local ν L f)]
    exact best ν' hf (predict_test ν L hf) (predict_local ν L f)
  · rw [← utility_self ν' L hf, ← hutil _ (predict_test ν' L hf) (predict_local ν' L f)]
    exact best ν hf (predict_test ν' L hf) (predict_local ν' L f)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy.Sign
end
