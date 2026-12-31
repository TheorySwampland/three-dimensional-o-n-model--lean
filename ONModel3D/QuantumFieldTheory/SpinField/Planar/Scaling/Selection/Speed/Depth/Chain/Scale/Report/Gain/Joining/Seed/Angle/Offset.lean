module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Corner.Offset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The discarded fine corner sum depends only on the exterior spins.
The same correction works for every modified word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {L R t u m n : ℕ} {P : Sensor A 0 L} {κ δ : ℝ} {S T : Finset Site} {i j v : Site}
    {ν : ProbabilityMeasure Ω} {p : Reference.Letters A}
    {μ : Measure (Word A R × Ω)} [IsProbabilityMeasure μ]

open Reflect.Trial

variable {ℓ r : ℕ}

def adjusted (ν : ProbabilityMeasure Ω) (P : Sensor A 0 L)
    (μ : Measure (Word A R × Ω)) [IsProbabilityMeasure μ]
    (u t n ℓ : ℕ) (i : Site) (x : Word A R) (σ : Ω) :=
  rungAt ν P ℓ i x σ - residual P μ u t n ℓ i x σ

def fixedPart (ν : ProbabilityMeasure Ω) (P : Sensor A 0 L)
    (μ : Measure (Word A R × Ω)) [IsProbabilityMeasure μ]
    (u t n ℓ : ℕ) (z : Word A R) (σ : Ω) :=
  (∑ i ∈ box n, adjusted ν P μ u t n ℓ i z σ) - base P μ u t z z σ

theorem fixedPart_measurable (h : Reported ν p P κ δ)
    (μ : Measure (Word A R × Ω)) [IsProbabilityMeasure μ] (u t n ℓ : ℕ) (z : Word A R) :
    Measurable (fixedPart ν P μ u t n ℓ z) := by
  obtain ⟨_,hb⟩ := rungAt_test (R := R) h ℓ
  have ha (i : Site) : Measurable (adjusted ν P μ u t n ℓ i z) :=
    (hb i z).1.sub (residual_measurable h μ u t n ℓ i z)
  have he (i : Site) : Measurable (Angle.reading P μ u t i z) :=
    stepScore_measurable h μ _ _ _ z
  exact (Finset.measurable_fun_sum _ fun i _ => ha i).sub
    ((Finset.measurable_fun_sum _ fun i _ => he i).sub (measurable_load P _ _))

theorem adjusted_difference (h : Reported ν p P κ δ)
    (μ : Measure (Word A R × Ω)) [IsProbabilityMeasure μ] (ht : 1 ≤ t)
    (hu : u+(ℓ+1+7) ≤ n) (hR : n+3*ℓ ≤ R) (hr : r+t ≤ u)
    {x z : Word A R} {σ τ : Ω} (hx : ∀ j ∉ box r, Carrier.extend x j = Carrier.extend z j)
    (hs : ∀ w, index 0 L w ∉ box u → σ w = τ w) :
    (∑ i ∈ box n, adjusted ν P μ u t n ℓ i x σ) - (∑ i ∈ box n, adjusted ν P μ u t n ℓ i z τ) =
      (∑ i ∈ box u, Angle.reading P μ u t i x σ) - ∑ i ∈ box u, Angle.reading P μ u t i z τ := by
  have h₁ := corner_difference h t hu (Nat.le_add_right n (2*ℓ)) (by omega)
    (x := x) (z := z) (fun j hj => hx j fun he => hj (Critical.Cut.box_subset (by omega) he)) hs
  have h₂ : (∑ i ∈ box u, Angle.reading P μ u t i x σ) - ∑ i ∈ box u, Angle.reading P μ u t i z τ =
      (∑ i ∈ box n, Angle.reading P μ u t i x σ) - ∑ i ∈ box n, Angle.reading P μ u t i z τ := by
    rw [← sum_sub_distrib,← sum_sub_distrib]
    exact sum_subset (Critical.Cut.box_subset (by omega)) fun _ _ hi =>
      sub_eq_zero.mpr (weighted_exterior P μ ht (by omega) hr hi hx hs)
  simp only [adjusted,residual,sum_sub_distrib]
  linear_combination h₁ - h₂

theorem fixedPart_exterior (h : Reported ν p P κ δ)
    (μ : Measure (Word A R × Ω)) [IsProbabilityMeasure μ] (ht : 1 ≤ t) (htu : t ≤ u)
    (hu : u+(ℓ+1+7) ≤ n) (hR : n+3*ℓ ≤ R) (z : Word A R)
    {σ τ : Ω} (hs : ∀ w, index 0 L w ∉ box u → σ w = τ w) :
    fixedPart ν P μ u t n ℓ z σ = fixedPart ν P μ u t n ℓ z τ := by
  have he := adjusted_difference h μ ht hu hR (r := 0) (by omega) (x := z) (z := z) (fun _ _ => rfl) hs
  rw [fixedPart,fixedPart,base,base,load_congr P _ _ hs]
  linear_combination he

theorem base_eq (h : Reported ν p P κ δ)
    (μ : Measure (Word A R × Ω)) [IsProbabilityMeasure μ] (ht : 1 ≤ t)
    (hu : u+(ℓ+1+7) ≤ n) (hR : n+3*ℓ ≤ R) (hr : r+t ≤ u)
    {x z : Word A R} (hx : ∀ j ∉ box r, Carrier.extend x j = Carrier.extend z j) (σ : Ω) :
    base P μ u t x z σ =
      (∑ i ∈ box n, adjusted ν P μ u t n ℓ i x σ) - fixedPart ν P μ u t n ℓ z σ := by
  have he := adjusted_difference h μ ht hu hR hr hx (σ := σ) (τ := σ) (fun _ _ => rfl)
  rw [fixedPart,base,base]
  linear_combination -he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle
end
