module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Energy.Expansion
import Mathlib.Tactic.Positivity

/-! Use a single spin marginal of fixed size to reach the initial
nonzero reading at radius nine. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Energy

open MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed.Construction.Mesh.Root
open Block (region index tile)
open Stress.Fixed (IsBoundedObservable)
open Recovery.Letter (Sensor Word)
local notation "Ω" => SpinConfiguration 2
open scoped Classical ENNReal ProbabilityTheory
open Real (exp)
open Angle (TruncatesAt)
variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {L N n t k m R : ℕ} {P : Sensor A 0 L}
    {μ : Measure (Word A N × Ω)} [IsProbabilityMeasure μ]
    {ν : ProbabilityMeasure Ω} {p : Reference.Letters A}
    {C H d κ δ X : ℝ} {v : Site}

def Opening (ν : ProbabilityMeasure Ω) (κ : ℝ) (B : ℕ → ℝ) (k : ℕ) (C D : ℝ) :=
  ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {L N m : ℕ} {P : Sensor A 0 L} {p : Reference.Letters A} {δ : ℝ}
    {μ : Measure (Word A N × Ω)} [IsProbabilityMeasure μ],
    Reported ν p P κ δ → m+3 ≤ N → 1 ≤ L →
    Tame ν.toMeasure B (fun σ => reading L σ - ∫ τ, reading L τ ∂ν.toMeasure) →
    Density ν μ L (m+6+1) (exp (volume 6*C)) →
    Density ν μ L (m+2+1) (exp (volume 2*C)) →
    Density ν μ L (m+3+1) (exp (volume 3*C)) →
    ∀ a ∈ box m, lpNorm (term ν P a 3) k μ ≤ D

theorem opening (hν : IsFreeBoundaryState betaChi ν) (hk : 1 ≤ k) (hκ : 0 < κ)
    (hκ' : κ ≤ 1) (B : ℕ → ℝ) (C : ℝ) :
    ∃ D > (0:ℝ), Opening ν κ B k C D := by
  obtain ⟨M,hM,hm⟩ := start hν B κ (volume 6*C) hk
  obtain ⟨D,hD,hd⟩ := prices hν hk hκ hκ' C (Real.exp_pos 3).le zero_lt_one
  refine ⟨M+D+D,by positivity,?_⟩
  intro A _ _ _ _ L N m P p δ μ _ h hn hL ht h₆ h₂ h₃ a ha
  have h₁ := hm h hL ht h₆ a ha
  refine (lpNorm_le_lpNorm_add_lpNorm_sub' (term_mem h a 2 k)
    (by exact_mod_cast hk)).trans (add_le_add ?_ ?_)
  · refine (lpNorm_le_lpNorm_add_lpNorm_sub' (term_mem h a 1 k)
      (by exact_mod_cast hk)).trans (add_le_add h₁ ?_)
    exact hd.small (R := 1) hD h le_rfl (by decide) (by omega) h₂ ha
  exact hd.small (R := 2) hD h (by decide) le_rfl hn h₃ ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Energy
end
