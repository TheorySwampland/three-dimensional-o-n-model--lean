module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Twin.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Advance
import Mathlib.Tactic.Linarith

/-! The reflected product provides both the remote test bound and the
square density of the physical exterior vector. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside

open Filter MeasureTheory NonGaussian StatisticalMechanics Stress.Fixed
open Recovery.Plane (face)
open Equator.Loop.Time.Light.Plane (Whole)

local notation "Ω" => SpinConfiguration 2

private theorem whole_norm_sq {ν : ProbabilityMeasure Ω} (v : Whole ν) :
    ‖v‖^2 = ∫ σ, ‖v.val σ‖^2 ∂ν.toMeasure := by
  change ‖v.val‖^2 = _
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def, ← integral_re]
  · exact integral_congr_ae (.of_forall fun σ => inner_self_eq_norm_sq (𝕜 := ℂ) (v.val σ))
  · exact L2.integrable_inner _ _

theorem twin_inputs {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ K : ℕ, 4 ≤ K ∧ ∀ᶠ r : ℕ in atTop,
      ∀ p ≥ 16*(128*r+1), ∀ F : Observable, IsBoundedObservable F →
        DependsOn F (box (128*r+1) : Set Site) → (∀ σ, F σ ∈ Set.Icc (0 : ℝ) 1) →
        let X : Observable := fun σ => Deletion.normalized ν (64*r) σ * F σ
        let A := twin p X
        IsBoundedObservable X ∧ DependsOn X (box (128*r+1) : Set Site) ∧ (∀ σ, 0 ≤ X σ) ∧
        IsBoundedObservable A ∧ DependsOn A (box (K*p) : Set Site) ∧ (∀ σ, 0 ≤ A σ) ∧
        (∫ σ, A σ ∂ν.toMeasure) ≤ C ∧
        (∀ f : Observable, IsBoundedObservable f → DependsOn f (box (K*p) : Set Site)ᶜ →
          (∀ σ, f σ ∈ Set.Icc (0 : ℝ) 2) →
          (∫ σ, A σ * f σ ∂ν.toMeasure) ≤ C * (∫ σ, f σ ∂ν.toMeasure) + 2*δ) ∧
        ∀ hX : IsBoundedObservable X,
          ‖V ν p X hX‖ ≤ Real.sqrt C ∧
          (∀ᵐ σ ∂ν.toMeasure, ∃ t : ℝ, 0 ≤ t ∧ (V ν p X hX).val σ = (t : ℂ)) ∧
          ∀ D : Set Ω, MeasurableSet[face] D →
            (∫ σ in D, ‖(V ν p X hX).val σ‖^2 ∂ν.toMeasure) = ∫ σ in D, A σ ∂ν.toMeasure := by
  obtain ⟨C,hC,hcenter⟩ := twin_centered hν
  obtain ⟨_,_,hprice⟩ := priced_wide hν
  refine ⟨C,hC,fun δ hδ => ?_⟩
  obtain ⟨K,hK,h⟩ := hcenter δ hδ
  refine ⟨K,hK,?_⟩
  filter_upwards [h,hprice] with r hr hp' p hp F hF hf hu
  let X : Observable := fun σ => Deletion.normalized ν (64*r) σ * F σ
  let A := twin p X
  obtain ⟨hX,hxs,hxp,_⟩ := hp' F hF hf hu
  obtain ⟨hm,hout⟩ := hr p hp F hF hf hu
  have hsp : 128*r+1 ≤ p := by omega
  have hA := twin_bounded p hX
  have hAs := dependsOn_box_mono (Nat.mul_le_mul_right p hK) (twin_support hxs hsp)
  refine ⟨hX,hxs,hxp,hA,hAs,twin_nonneg p hxp,hm,?_,?_⟩
  · intro f hfb hfs hfp
    let H : Observable := (1/2 : ℝ) • f
    have hHb : IsBoundedObservable H := hfb.smul _
    have hHs : DependsOn H (box (K*p) : Set Site)ᶜ :=
      fun _ _ he => congrArg ((1/2 : ℝ) * ·) (hfs he)
    have hH (σ : Ω) : |H σ| ≤ 1 := by
      change |(1/2 : ℝ)*f σ| ≤ 1
      have hn := (hfp σ).1
      rw [abs_of_nonneg (mul_nonneg (by norm_num) hn)]
      linarith only [(hfp σ).2]
    have hc := (abs_le.mp (hout H hHb hHs hH)).2
    have h₁ : (∫ σ, A σ * H σ ∂ν.toMeasure) = (1/2 : ℝ) * ∫ σ, A σ * f σ ∂ν.toMeasure := by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun σ => mul_left_comm (A σ) (1/2 : ℝ) (f σ))
    have h₂ : (∫ σ, H σ ∂ν.toMeasure) = (1/2 : ℝ) * ∫ σ, f σ ∂ν.toMeasure :=
      integral_const_mul _ _
    change (∫ σ, A σ * H σ ∂ν.toMeasure) -
      (∫ σ, A σ ∂ν.toMeasure) * (∫ σ, H σ ∂ν.toMeasure) ≤ δ at hc
    rw [h₁,h₂] at hc
    have hmf : (∫ σ, A σ ∂ν.toMeasure)*(∫ σ, f σ ∂ν.toMeasure) ≤
        C*(∫ σ, f σ ∂ν.toMeasure) :=
      mul_le_mul_of_nonneg_right hm (integral_nonneg fun σ => (hfp σ).1)
    linarith only [hc,hmf]
  · intro hb
    have hd (D : Set Ω) (hD : MeasurableSet[face] D) :
        (∫ σ in D, ‖(V ν p X hb).val σ‖^2 ∂ν.toMeasure) = ∫ σ in D, A σ ∂ν.toMeasure :=
      V_density hν p X hb hxs hsp hD
    refine ⟨?_,?_,hd⟩
    · have hs := hd Set.univ MeasurableSet.univ
      simp only [setIntegral_univ, ← whole_norm_sq] at hs
      have hh := Real.sqrt_le_sqrt (hs.le.trans hm)
      rwa [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] at hh
    · filter_upwards [V_nonneg ν p X hb hxp] with σ hσ
      refine ⟨((V ν p X hb).val σ).re,hσ.1,?_⟩
      change (V ν p X hb).val σ = (((V ν p X hb).val σ).re : ℂ)
      exact Complex.ext rfl hσ.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside
end
