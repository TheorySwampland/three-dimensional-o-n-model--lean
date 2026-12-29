module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.History.Moment.Choose.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.History.Moment.Sixth

/-! A sixth moment at a wall inside the final observation scale.
Only the finite prediction record before that scale is required. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.History.Moment

open Critical MeasureTheory Filter
open Stress.Fixed Stress.Fixed.Construction
open Displacement.Posterior
open Displacement.Report (wall)
open Displacement.Odd (width)

variable {r b : ℕ} {ρ C A K : ℝ}

theorem wall_moment_uniform (hc : Costs b C A) (hρ₀ : 0 < ρ) (hρ : ρ < 3) (hk : 0 < K) :
    ∃ D : ℕ, 0 < D ∧ ∃ L > (0:ℝ), ∀ r N : ℕ, b ≤ r → D*r ≤ N →
      ∀ X : Observable, Local r X → (∀ σ, |X σ| ≤ K) →
      (∀ s : ℕ, r ≤ s → s ≤ N → prediction X s ≤ K * ((r:ℝ)/s)^ρ) →
      ∃ m : ℕ, r ≤ m ∧ 64*m ≤ N ∧
        normMoment m 6 (wall m X) ≤ L * (((r:ℝ)/N)^ρ)^6 := by
  obtain ⟨d,L,hL,h⟩ := sixth_uniform hc hρ hk
  exact wall_moment_of_sixth hc hρ₀ hL h

theorem wall_moment (hc : Costs r C A) (hρ₀ : 0 < ρ) (hρ : ρ < 3) (hk : 0 < K) :
    ∃ L > (0:ℝ), ∀ᶠ N : ℕ in atTop, ∀ X : Observable, Local r X → (∀ σ, |X σ| ≤ K) →
      (∀ s : ℕ, r ≤ s → s ≤ N → prediction X s ≤ K * ((r:ℝ)/s)^ρ) →
      ∃ m : ℕ, r ≤ m ∧ 64*m ≤ N ∧
        normMoment m 6 (wall m X) ≤ L * (((r:ℝ)/N)^ρ)^6 := by
  obtain ⟨D,_,L,hL,h⟩ := wall_moment_uniform hc hρ₀ hρ hk
  exact ⟨L,hL,(eventually_ge_atTop (D*r)).mono (fun N hN => h r N le_rfl hN)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.History.Moment
