module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Contact
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Result

/-! A lattice alternative at the free XY threshold. Either the magnetic
and charge susceptibilities have strict relative powers, with a
uniform fourth deficit, or one sequence of charge readings converges
to a unit point mass and loses its normalized second moment. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis

open Filter NonGaussian QFTInfra.Foundation
open IntegerCharge.Growth.History (State)
open Harmonic.Spatial (point)
open Threshold (axial)
open scoped Topology

/-- The moment is normalized by its own charge mass. Failure of
the power estimates gives the same sequence for every continuous
compactly supported test and every positive separation. -/
theorem powers_or_contact {ν : State} (hν : IsFreeBoundaryState betaChi ν) :
    ((∃ δ A : ℝ, 0 < δ ∧ 1 ≤ A ∧ ∀ R : ℕ, Charge.Regular (Charge.mass ν) δ A R) ∧
      (∃ b : ℝ, 0 < b ∧ ∀ᶠ j : ℕ in atTop, b ≤ secondMoment ν j) ∧
      (∃ ζ : ℝ, 0 < ζ ∧ ∀ᶠ R : ℕ in atTop, ζ ≤ Charge.gap ν R) ∧
      ∃ η c C : ℝ, 0 < η ∧ η ≤ 1/8 ∧ 0 < c ∧ 0 < C ∧
        ∀ r R : ℕ, 1 ≤ r → r ≤ R →
          c * ((R : ℝ)/r)^(3/2+η) ≤ boxSum ν R / boxSum ν r ∧
          boxSum ν R / boxSum ν r ≤ C * ((R : ℝ)/r)^(2-η) ∧
          c * ((R : ℝ)/r)^(1+η) * axial ν R ≤ axial ν r ∧
          axial ν r ≤ C * ((R : ℝ)/r)^(3/2-η) * axial ν R) ∨
    (∃ v : ℕ → ℕ, StrictMono v ∧ Tendsto (fun n => secondMoment ν (v n)) atTop (𝓝 0) ∧
      (∀ d ε : ℝ, 0 < d → 0 < ε → ∀ᶠ n in atTop, ∀ x : Site, d ≤ ‖point (v n) x‖ →
        ((2:ℝ)^(v n))^3 * Charge.kernel ν x / Charge.mass ν (2^(v n)) ≤ ε) ∧
      ∀ f : Point 2 → ℝ, Continuous f → HasCompactSupport f →
        Tendsto (fun n => (∑' x : Site, Charge.kernel ν x * f (point (v n) x)) /
          Charge.mass ν (2^(v n))) atTop (𝓝 (f 0))) := by
  by_cases h : ∃ c : ℝ, 0 < c ∧ ∀ᶠ j : ℕ in atTop, c * Charge.mass ν (2^j) ≤ volumeWeight ν j
  · have ht := (charge_criterion hν).mp h
    refine .inl ⟨ht,(moment_iff hν).mp h,?_,?_⟩
    · obtain ⟨δ,A,hδ,hA,ha⟩ := ht
      obtain ⟨ζ,hζ,hg⟩ := Charge.regular_gap hν hδ hA (Dipole.fixed_leg_bound hν)
        (Dipole.across_bound hν) (Encounter.encounter_bound hν hδ hA)
      exact ⟨ζ,hζ,hg.mono fun R hr => hr (ha R)⟩
    · obtain ⟨c,hc,he⟩ := h
      exact powers_of_charge_axis hν hc he
  · exact .inr (contact hν h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis
