module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Shell.Cross.Product

/-! The separate tests are uniform at every fixed width, along a sequence
of rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Cross

open Stress Stress.Fixed Stress.Fixed.Shell Stress.Fixed.Shell.Cross
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Critical NonGaussian Construction Construction.WallGate Filter MeasureTheory
open scoped Topology

variable {θ : ℕ → ℝ} {μ : ℕ → ProbabilityMeasure (SpinConfiguration 2)}

open Stress.Fixed.Shell.Slide (Arm coord)

variable {n r : ℕ → ℕ} {X : ℕ → Observable} {L M : ℕ} {d ε : ℝ}

theorem products (hν : ∀ j, Row (θ j) (μ j)) (hb : Current.BoundedTwist)
    (ht : Trial θ μ n r X) (hL : 256 ≤ L) (he : 0 < ε) :
    ∀ᶠ j in atTop, Joint.Products (θ j) (volume (n j / 2) (n j / L))
      (output (n j / 2) (n j / L)) (prepared (θ j) (n j) (X j)) ε := by
  classical
  let P (j : ℕ) := Joint.Products (θ j) (volume (n j / 2) (n j / L))
    (output (n j / 2) (n j / L)) (prepared (θ j) (n j) (X j)) ε
  have select (j : ℕ) : ∃ g : Arm → Observable, (∀ i, Continuous (g i)) ∧
      (∀ i, DependsOn (g i) (output (n j / 2) (n j / L) i : Set Site)) ∧
      (∀ i σ, |g i σ| ≤ 1) ∧
      (|∫ σ, prepared (θ j) (n j) (X j) σ * ∏ i, g i σ
        ∂(volumeLaw (θ j) (volume (n j / 2) (n j / L)) 0 (exterior 0)).toMeasure| ≤ ε → P j) := by
    by_cases hh : P j
    · exact ⟨fun _ _ => 0, fun _ => continuous_const, fun _ ⦃_ _⦄ _ => rfl,
        fun _ _ => by simp, fun _ => hh⟩
    unfold P Joint.Products at hh
    push Not at hh
    obtain ⟨g, hc, hs, hu, hx⟩ := hh
    exact ⟨g, hc, hs, hu, fun h => (hx.not_ge h).elim⟩
  choose g hc hs hu hm using select
  exact (product_small hν hb ht hL g hc hs hu he).mono fun j hj => hm j hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Cross
end
