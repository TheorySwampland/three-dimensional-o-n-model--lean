module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Estimate.Right
import Mathlib.Tactic.Ring

/-! Replace the complete exponent by a bounded difference. Its
error is the sum of the local first-word errors and a single exterior
clipping error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open Reference (entries Homogeneous)
open Network.Eliminate.Origin.Point.Trim (clip)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

local notation "Test₀" => Stress.Fixed.Gap.Report.Test

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {L R t u m n r b ℓ d : ℕ} {P : Sensor A 0 L} {κ δ : ℝ} {S T : Finset Site} {i j v : Site}
    {ν : ProbabilityMeasure Ω} {p : Reference.Letters A}
    {μ : Measure (Word A R × Ω)} [IsProbabilityMeasure μ]

/-- Bounded substitute for the true exponent. -/
def surrogate (ν : ProbabilityMeasure Ω) (p : Reference.Letters A) (P : Sensor A 0 L)
    (u t n ℓ : ℕ) (M : ℝ) (x z : Word A R) (σ : Ω) : ℝ :=
  clippedSum ν P ℓ M n x σ - clippedOffset ν p P u t n ℓ M z σ

namespace Setting

variable {h : Reported ν p P κ δ} {a M D : ℝ} {ξ : Word A R → Word A R → ℝ}
    (s : Setting h ℓ m r n R u t a M)

include s

theorem surrogate_test (x z : Word A R) :
    Test₀ (surrogate ν p P u t n ℓ M x z) (2*sumBound R M) := by
  refine ⟨(s.sum_test x).1.sub (s.offset_test z).1, fun σ => ?_⟩
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add ((s.sum_test x).2 σ) ((s.offset_test z).2 σ))

theorem surrogate_loss {x z : Word A R} (hx : ∀ j ∉ box r, Carrier.extend x j = Carrier.extend z j) :
    (∫ σ, loss (contrast ν p P u t x z σ - surrogate ν p P u t n ℓ M x z σ) ∂draw ν p P u t x z) ≤
      (∫ σ, loss (∑ i ∈ box n, errorAt ν p P u t n ℓ M i x σ) ∂draw ν p P u t x z) +
      ∫ σ, loss (offset ν p P u t n ℓ z σ - clippedOffset ν p P u t n ℓ M z σ)
        ∂draw ν p P u t x z := by
  let ρ := draw ν p P u t x z
  have : IsProbabilityMeasure ρ := s.draw_probability x z
  have hi := (loss_test (Finset.measurable_fun_sum (box n) fun i _ =>
    s.error_measurable i x)).integrable ρ
  have hj := (s.offset_error_test z).integrable ρ
  refine le_trans ?_ (integral_add hi hj).le
  refine integral_mono_of_nonneg (.of_forall fun _ => loss_nonneg _) (hi.add hj)
    (.of_forall fun σ => ?_)
  have he : contrast ν p P u t x z σ - surrogate ν p P u t n ℓ M x z σ =
      (∑ i ∈ box n, errorAt ν p P u t n ℓ M i x σ) -
        (offset ν p P u t n ℓ z σ - clippedOffset ν p P u t n ℓ M z σ) := by
    rw [contrast_eq h s.interior s.buffer s.packed s.inner hx]
    simp only [surrogate,clippedSum,errorAt,sum_sub_distrib]
    ring
  exact (congrArg loss he).trans_le (loss_sub _ _)

theorem surrogate_predict (x z : Word A R) :
    |(∫ σ, surrogate ν p P u t n ℓ M x z σ ∂draw ν p P u t x z) -
      (windowField (Tier.layers h) (3*ℓ) n x - windowField (Tier.layers h) (3*ℓ) n z)| ≤
    |(∫ σ, clippedSum ν P ℓ M n x σ ∂draw ν p P u t x z) -
      windowField (Tier.layers h) (3*ℓ) n x| +
    |(∫ σ, clippedOffset ν p P u t n ℓ M z σ ∂draw ν p P u t x z) -
      windowField (Tier.layers h) (3*ℓ) n z| := by
  have := s.draw_probability x z
  unfold surrogate
  rw [integral_sub ((s.sum_test x).integrable _) ((s.offset_test z).integrable _),sub_sub_sub_comm]
  exact abs_sub _ _

end Setting

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial
end
