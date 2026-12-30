module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Draw.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! A trial law on full spin configurations. The outer word fixes the
posterior outside the sampled region. The inner word directs its updates. -/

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
    {L R t u m n : ℕ} {P : Sensor A 0 L} {κ δ : ℝ} {S T : Finset Site} {i j v : Site}
    {ν : ProbabilityMeasure Ω} {p : Reference.Letters A}
    {μ : Measure (Word A R × Ω)} [IsProbabilityMeasure μ]

/-- Apply every local update in the interior, starting from the posterior
for the second word. -/
def draw (ν : ProbabilityMeasure Ω) (p : Reference.Letters A) (P : Sensor A 0 L)
    (u t : ℕ) (y z : Word A R) : Measure Ω :=
  (P.posterior ν R z).withDensity fun σ =>
    ENNReal.ofReal (stageRatio P (samples ν p P R) u t (box u) y z σ)

theorem draw_prob (hν : IsFreeBoundaryState betaChi ν) (h : Reported ν p P κ δ)
    (hu : u ≤ R) (t : ℕ) (y z : Word A R) : IsProbabilityMeasure (draw ν p P u t y z) := by
  let μ := samples ν p P R
  obtain ⟨hm,B,hB⟩ := stageRatio_bounded h μ u t (box u) y z
  have hf : Test (stageRatio P μ u t (box u) y z) B := ⟨hm,hB⟩
  refine ⟨?_⟩
  rw [draw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hf.integrable _) (.of_forall fun σ =>
      (stageRatio_pos h μ u t (box u) y z σ).le),
    stage_mean hν h μ hu (stage_full u t),ENNReal.ofReal_one]

theorem draw_integral (h : Reported ν p P κ δ) (u t : ℕ) (y z : Word A R) (F : Ω → ℝ) :
    (∫ σ, F σ ∂draw ν p P u t y z) =
    ∫ σ, stageRatio P (samples ν p P R) u t (box u) y z σ * F σ ∂P.posterior ν R z := by
  let μ := samples ν p P R
  rw [draw,integral_withDensity_eq_integral_toReal_smul
    (stageRatio_bounded h μ u t (box u) y z).1.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (.of_forall fun σ => by
    simp only [smul_eq_mul,ENNReal.toReal_ofReal (stageRatio_pos h μ u t (box u) y z σ).le]
    rfl)

theorem draw_exterior (hν : IsFreeBoundaryState betaChi ν) (h : Reported ν p P κ δ)
    (hu : u ≤ R) (t : ℕ) (y z : Word A R) {F : Ω → ℝ} (hF : IsBoundedObservable F)
    (hs : ∀ σ τ, (∀ w, index 0 L w ∉ box u → σ w = τ w) → F σ = F τ) :
    (∫ σ, F σ ∂draw ν p P u t y z) = ∫ σ, F σ ∂P.posterior ν R z := by
  rw [draw_integral h]
  exact stage_exterior hν h _ hu (stage_full u t) y z hF hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial
end
