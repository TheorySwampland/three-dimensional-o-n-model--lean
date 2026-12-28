module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross.Product

/-!
# Uniform separate tests at every fixed aspect ratio

The separate tests may be chosen independently at every width. A
choice of a violating test at every bad index converts any failure
of uniformity into a single sequence.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Critical NonGaussian Construction Construction.WallGate Filter MeasureTheory
open scoped Topology

namespace Cross

open Slide (Arm coord)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {n r : ℕ → ℕ} {X : ℕ → Observable} {L M : ℕ} {d ε : ℝ}

theorem products (hν : IsFreeBoundaryState betaChi ν) (hb : Current.BoundedTwist)
    (ht : Trial ν n r X) (hL : 256 ≤ L) (he : 0 < ε) :
    ∀ᶠ j in atTop, Joint.Products betaChi (volume (n j / 2) (n j / L))
      (output (n j / 2) (n j / L)) (prepared (n j) (X j)) ε := by
  classical
  let P (j : ℕ) := Joint.Products betaChi (volume (n j / 2) (n j / L))
    (output (n j / 2) (n j / L)) (prepared (n j) (X j)) ε
  have select (j : ℕ) : ∃ g : Arm → Observable, (∀ i, Continuous (g i)) ∧
      (∀ i, DependsOn (g i) (output (n j / 2) (n j / L) i : Set Site)) ∧
      (∀ i σ, |g i σ| ≤ 1) ∧
      (|∫ σ, prepared (n j) (X j) σ * ∏ i, g i σ
        ∂(volumeLaw betaChi (volume (n j / 2) (n j / L)) 0 (exterior 0)).toMeasure| ≤ ε → P j) := by
    by_cases hh : P j
    · exact ⟨fun _ _ => 0, fun _ => continuous_const, fun _ ⦃_ _⦄ _ => rfl,
        fun _ _ => by simp, fun _ => hh⟩
    unfold P Joint.Products at hh
    push Not at hh
    obtain ⟨g, hc, hs, hu, hx⟩ := hh
    exact ⟨g, hc, hs, hu, fun h => (hx.not_ge h).elim⟩
  choose g hc hs hu hm using select
  exact (product_small hν hb ht hL g hc hs hu he).mono fun j hj => hm j hj

end Cross

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
