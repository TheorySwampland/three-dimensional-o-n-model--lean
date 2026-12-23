module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State.Potential

/-! The potential theoretic input. It concerns only a positive Yukawa mixture whose killed chains have the moments of nonnegative clocks, and mentions no lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State

open MeasureTheory Filter QFTInfra.Foundation Threshold
open Harmonic (Limit.Joint)
open Harmonic.Spectrum (Yukawa)
open Height.Wave (Space)
open scoped Topology InnerProductSpace

/-- A multiple of a normalized Yukawa mixture with a subquadratic
singularity, together with positivity of all its killed chains. -/
def Kernel (U : Space → ℝ) : Prop :=
  ∃ (g : Point 2 → ℝ) (μ : Measure ℝ) (α A γ : ℝ), 0 < α ∧ γ < 2 ∧ Yukawa g μ ∧
    (∀ X : Point 2, X ≠ 0 → ‖X‖ ≤ 1 → g X ≤ A * ‖X‖^(-γ)) ∧
    g (Harmonic.Pair.axisPoint 1) = 1 ∧ U = potential α g ∧ Bridged U

/-- Survival of the continuous cone potential. The law `ρ` of the clock is
only known through its moments, and the endpoint response is bounded and Lipschitz. -/
def PotentialBound : Prop :=
  ∀ ξ : ℝ, 0 < ξ → ∃ B C : ℝ, 8 ≤ B ∧ 0 < C ∧ ∀ U : Space → ℝ, Kernel U →
    ∀ r : ℝ, 0 < r → r < 1/4 → ∀ e : Space, ‖e‖ = 1 →
    ∀ H : Space → ℝ, LipschitzWith 1 H → (∀ x, |H x| ≤ 1) →
    ∀ ρ : Measure ℝ, IsFiniteMeasure ρ → ρ (Set.Iio 0) = 0 →
      (∀ j : ℕ, Integrable (fun t => t^j) ρ ∧ (∫ t, t^j ∂ρ) = chain U (rate U r B e) H j) →
      (∫ t, Real.exp (-t) ∂ρ) ≤ C * r^(-ξ) * Real.sqrt (ball U r / ball U 1)

theorem green_kernel {ν : ProbabilityMeasure (SpinConfiguration 2)} {η α : ℝ} {v : ℕ → ℕ}
    (h : Limit.Joint ν η atTop v) (hη : 0 < η) (hη' : η < 1/8) (hα : 0 < α)
    (hb : Bridged (potential α (green ν v))) : Kernel (potential α (green ν v)) := by
  obtain ⟨μ,hg⟩ := green_yukawa h hη hη'
  obtain ⟨A,_,hA⟩ := Harmonic.Pair.powers h
  exact ⟨green ν v,μ,α,A,Long.Profile.gain η,hα,Long.Profile.gain_lt hη,hg,
    fun X hx hX => (hA X hx hX).1,Harmonic.Pair.unit_value h _,rfl,hb⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State
end
