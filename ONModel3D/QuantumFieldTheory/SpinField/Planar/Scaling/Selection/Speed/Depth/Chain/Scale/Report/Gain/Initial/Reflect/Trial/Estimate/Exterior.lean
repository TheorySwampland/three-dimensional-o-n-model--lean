module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Estimate.Posterior

/-! The trial preserves every bounded test of the exterior offset.
This applies to its clipped value and its own clipping loss. -/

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

def clippedOffset (ν : ProbabilityMeasure Ω) (p : Reference.Letters A) (P : Sensor A 0 L)
    (u t n ℓ : ℕ) (M : ℝ) (z : Word A R) (σ : Ω) : ℝ :=
  clip (sumBound R M) (offset ν p P u t n ℓ z σ)

namespace Setting

variable {h : Reported ν p P κ δ} {a M D : ℝ} {ξ : Word A R → Word A R → ℝ}
    (s : Setting h ℓ m r n R u t a M)

include s

theorem offset_test (z : Word A R) : Test₀ (clippedOffset ν p P u t n ℓ M z) (sumBound R M) :=
  clip_test (zero_le_one.trans s.one) (offset_measurable h u t n ℓ z)

theorem offset_error_test (z : Word A R) :
    Test₀ (fun σ => loss (offset ν p P u t n ℓ z σ - clippedOffset ν p P u t n ℓ M z σ)) 1 :=
  loss_test ((offset_measurable h u t n ℓ z).sub (s.offset_test z).1)

theorem offset_read (x z : Word A R) {B : ℝ} (g : ℝ → ℝ)
    (hg : Test₀ (fun σ => g (offset ν p P u t n ℓ z σ)) B) :
    (∫ σ, g (offset ν p P u t n ℓ z σ) ∂draw ν p P u t x z) =
      ∫ σ, g (offset ν p P u t n ℓ z σ) ∂P.posterior ν R z :=
  draw_exterior s.state h s.full t x z ⟨hg.1,B,hg.2⟩ fun _ _ hs =>
    congrArg g (offset_exterior h s.interior (by have := s.inner; omega) s.buffer s.packed z hs)

theorem offset_gap (z : Word A R) :
    |(∫ σ, clippedOffset ν p P u t n ℓ M z σ ∂P.posterior ν R z) -
      ∫ σ, clippedSum ν P ℓ M n z σ ∂P.posterior ν R z| ≤
      2 * sumBound R M * ∫ σ, loss (offset ν p P u t n ℓ z σ - clippedSum ν P ℓ M n z σ)
        ∂P.posterior ν R z := by
  let ρ := P.posterior ν R z
  have hi := (loss_test ((offset_measurable h u t n ℓ z).sub (s.sum_test z).1)).integrable ρ
  rw [← integral_sub ((s.offset_test z).integrable ρ) ((s.sum_test z).integrable ρ),
    ← integral_const_mul]
  exact abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (.of_forall fun _ => abs_nonneg _) (hi.const_mul _) (.of_forall fun σ =>
      clip_distance s.one ((s.sum_test z).2 σ) _))

theorem right_error (hD : 0 ≤ D) (hξ : Admissible p m r n D ξ) :
    payment ξ (fun x z => ∫ σ, loss (offset ν p P u t n ℓ z σ - clippedOffset ν p P u t n ℓ M z σ)
      ∂draw ν p P u t x z) ≤ D * (countBox R * costBound R a) := by
  let G (z : Word A R) := ∫ σ, loss (offset ν p P u t n ℓ z σ - clippedSum ν P ℓ M n z σ)
    ∂P.posterior ν R z
  have hg (z) : 0 ≤ G z := integral_nonneg fun _ => loss_nonneg _
  refine le_trans ?_ ((hξ.right hg).trans (mul_le_mul_of_nonneg_left s.offset_loss hD))
  refine payment_mono hξ.nonneg fun x z _ => ?_
  refine (s.offset_read x z (fun y => loss (y - clip (sumBound R M) y)) (s.offset_error_test z)).trans_le ?_
  have hi := loss_test ((offset_measurable h u t n ℓ z).sub (s.sum_test z).1)
  exact integral_mono_of_nonneg (.of_forall fun _ => loss_nonneg _) (hi.integrable _)
    (.of_forall fun σ => clip_loss ((s.sum_test z).2 σ) _)

end Setting

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial
end
