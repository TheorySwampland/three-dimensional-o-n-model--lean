module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Band.Stationary
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Split
import Mathlib.Tactic.Linarith

/-! All single-cell updates use the same key comparison. The sides
of the comparison may differ in their distant pinned cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed

open MeasureTheory ProbabilityTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open Recovery.Layer.Band.Tree (combine group)
open Angle (flat Exterior)
open Angle.Chart (conditional)
open Reflect.Trial (posterior_stays)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {L R t u m n : ℕ} {P : Sensor A 0 L} {κ δ : ℝ} {S T : Finset Site} {i j v : Site}
    {ν : ProbabilityMeasure Ω} {p : Reference.Letters A}
    {μ : Measure (Word A R × Ω)} [IsProbabilityMeasure μ]

open Reflect.Trial (key completion completion_fixed stepRatio step_deviation future step_error_test
  self_future future_subset completion_mean)
open Angle (AccurateAt)
variable {E : ℝ}

/-- Compare conditional true cells given arbitrary common local pins
and the same local reports. The far side can keep all its pins. -/
def CompareAt (P : Sensor A 0 L) (μ : Measure (Word A R × Ω)) (t n : ℕ) (E : ℝ) : Prop :=
  ∀ i ∈ box n, ∀ T ⊆ box R, i ∈ T →
    ∃ Z : Word A R × Ω → ℝ, (∃ B, Stress.Fixed.Gap.Report.Test Z B) ∧
      (∫ q, Z q ∂μ) ≤ E ∧
      ∀ q q' : Word A R × Ω, key L t T i q = key L t T i q' →
        ∀ f : Ω → ℝ, Stress.Fixed.Gap.Report.Test f 1 → DependsOn f (tile 0 L i : Set Site) →
          |(∫ ξ, f ξ ∂(resample P q.1 T q.2).toMeasure) -
            ∫ ξ, f ξ ∂(resample P q'.1 T q'.2).toMeasure| ≤ Z q + Z q'

def PinAt (P : Sensor A 0 L) (μ : Measure (Word A R × Ω)) (t n : ℕ) (E : ℝ) : Prop :=
  ∀ i ∈ box n, ∀ T ⊆ box R, i ∈ T →
    ∃ Z : Word A R × Ω → ℝ, (∃ B, Stress.Fixed.Gap.Report.Test Z B) ∧
      (∫ q, Z q ∂μ) ≤ E ∧
      ∀ q : Word A R × Ω, ∀ f : Ω → ℝ, Stress.Fixed.Gap.Report.Test f 1 →
        DependsOn f (tile 0 L i : Set Site) →
          |(∫ ξ, f ξ ∂(resample P q.1 T q.2).toMeasure) -
            ∫ ξ, f ξ ∂(resample P q.1 (T ∩ Trace.window t i) q.2).toMeasure| ≤ Z q

theorem CompareAt.accurate (hc : CompareAt P μ t n E) (h : Reported ν p P κ δ)
    (hs : Stationary P μ) (hn : n ≤ R) (u : ℕ) : AccurateAt P μ u t n (2*E) := by
  intro i hi
  let T := future R u t i
  have hi' : i ∈ T := self_future u t (Critical.Cut.box_subset hn hi)
  have hT : T ⊆ box R := future_subset ..
  let K := completion μ L t T i
  obtain ⟨Z,⟨B,hZ⟩,hmean,hpair⟩ := hc i hi T hT hi'
  obtain ⟨_,he⟩ := step_error_test h μ t T i
  change (∫ q, |stepRatio P μ t T i q.1 q.1 q.2 - 1| ∂μ) ≤ _
  rw [← hs T hT he]
  have hm := hZ.averaged K
  refine (integral_mono_of_nonneg (.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _)
    ((hZ.integrable μ).add (hm.integrable μ)) ?_).trans ?_
  · filter_upwards [completion_fixed μ L t T i] with q hq
    exact step_deviation h hi' hT q hZ hq (hpair q)
  rw [integral_add' (hZ.integrable μ) (hm.integrable μ)]
  have heq : (∫ q, ∫ q', Z q' ∂K q ∂μ) = ∫ q, Z q ∂μ := completion_mean L t T i hZ
  rw [heq,two_mul]
  exact add_le_add hmean hmean

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed
end
