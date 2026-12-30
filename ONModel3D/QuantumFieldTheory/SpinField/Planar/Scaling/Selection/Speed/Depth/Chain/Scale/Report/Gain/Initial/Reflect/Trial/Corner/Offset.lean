module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Corner.Difference
import Mathlib.Tactic.LinearCombination

/-! Isolate the part of the exponent that depends only on the
second report and the exterior spins. This allows both ends of the
comparison to be estimated without bounding the original bond terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {L R t u m n r b ℓ d : ℕ} {P : Sensor A 0 L} {κ δ : ℝ} {S T : Finset Site} {i j v : Site}
    {ν : ProbabilityMeasure Ω} {p : Reference.Letters A}
    {μ : Measure (Word A R × Ω)} [IsProbabilityMeasure μ]

/-- The second end of the exponent, unchanged under interior spin updates. -/
def offset (ν : ProbabilityMeasure Ω) (p : Reference.Letters A) (P : Sensor A 0 L)
    (u t n ℓ : ℕ) (z : Word A R) (σ : Ω) : ℝ :=
  (∑ i ∈ box n, rungAt ν P ℓ i z σ) - (∑ i ∈ box n, discrepancy ν p P u t n ℓ i z σ) -
    contrast ν p P u t z z σ

theorem offset_measurable (h : Reported ν p P κ δ) (u t n ℓ : ℕ) (z : Word A R) :
    Measurable (offset ν p P u t n ℓ z) := by
  obtain ⟨_,hb⟩ := rungAt_test (R := R) h ℓ
  exact ((Finset.measurable_fun_sum _ fun i _ => (hb i z).1).sub
    (Finset.measurable_fun_sum _ fun i _ => discrepancy_measurable h u t n ℓ i z)).sub
      (contrast_measurable h u t z z)

theorem offset_exterior (h : Reported ν p P κ δ) (ht : 1 ≤ t) (htu : t ≤ u)
    (hu : u+(ℓ+1+7) ≤ n) (hR : n+3*ℓ ≤ R) (z : Word A R)
    {σ τ : Ω} (hs : ∀ w, index 0 L w ∉ box u → σ w = τ w) :
    offset ν p P u t n ℓ z σ = offset ν p P u t n ℓ z τ := by
  have he := discrepancy_difference h ht hu hR (r := 0) (by omega) (x := z) (z := z) (fun _ _ => rfl) hs
  rw [offset,offset,contrast,contrast,load_congr P _ _ hs]
  linear_combination he

theorem contrast_eq (h : Reported ν p P κ δ) (ht : 1 ≤ t)
    (hu : u+(ℓ+1+7) ≤ n) (hR : n+3*ℓ ≤ R) (hr : r+t ≤ u)
    {x z : Word A R} (hx : ∀ j ∉ box r, Carrier.extend x j = Carrier.extend z j) (σ : Ω) :
    contrast ν p P u t x z σ =
      (∑ i ∈ box n, rungAt ν P ℓ i x σ) - (∑ i ∈ box n, discrepancy ν p P u t n ℓ i x σ) -
        offset ν p P u t n ℓ z σ := by
  have he := discrepancy_difference h ht hu hR hr hx (σ := σ) (τ := σ) (fun _ _ => rfl)
  rw [offset,contrast,contrast]
  linear_combination -he

theorem contrast_self (ν : ProbabilityMeasure Ω) (p : Reference.Letters A) (P : Sensor A 0 L)
    (hu : u ≤ R) (t : ℕ) (z : Word A R) (σ : Ω) :
    contrast ν p P u t z z σ =
      ∑ i ∈ box u, (score ν p P u t i z σ - increment P (Carrier.extend z) (future R u t i) i σ) := by
  rw [contrast,sum_sub_distrib,sum_increments P hu t]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial
end
