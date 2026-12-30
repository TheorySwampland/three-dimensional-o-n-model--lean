module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Local.Step
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp

/-! Replacing the density of one cell integrates against the local
sampling rule. Tests of the cell alone are averaged over completions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open LayerBridge.Exterior (read)
open ProbabilityTheory
open scoped ProbabilityTheory
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {L R t : ℕ} {P : Sensor A 0 L} {κ δ : ℝ} {T : Finset Site} {i : Site}
    {ν : ProbabilityMeasure Ω} {p : Reference.Letters A}
    {μ : Measure (Word A R × Ω)} [IsProbabilityMeasure μ]

/-- Applying one factor replaces the true conditional law of this cell.
The test may read all earlier spins. -/
theorem redraw_ratio (h : Reported ν p P κ δ) (μ : Measure (Word A R × Ω)) [IsProbabilityMeasure μ]
    (t : ℕ) (hi : i ∈ T) (hT : T ⊆ box R) (y z : Word A R) (σ : Ω)
    {F : Ω → ℝ} (hF : IsBoundedObservable F)
    (hs : ∀ a b : Ω, (∀ w, index 0 L w ∉ T.erase i → a w = b w) → F a = F b) :
    (∫ τ, stepRatio P μ t T i y z τ * F τ ∂(resample P z T σ).toMeasure) =
    ∫ ξ, localDensity P μ t T i y (fillRegion (tile 0 L i) σ ξ) * F (fillRegion (tile 0 L i) σ ξ)
      ∂reference 2 (tile 0 L i) := by
  obtain ⟨B,hB⟩ := stepRatio_bounds h μ t T i
  have hr : IsBoundedObservable (stepRatio P μ t T i y z) := ⟨(hB y z).1.1,B,(hB y z).1.2⟩
  rw [← density_resample P z hT hi (hr.mul hF) (fun a b ha => congrArg₂ (· * ·)
    (stepRatio_congr P μ t y z ha) (hs a b ha)) σ]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  dsimp only [stepRatio]
  rw [← mul_assoc,mul_div_cancel₀ _ (density_pos ..).ne']

/-- A test of this cell under the local update is a mixture of its
expectations given all earlier spins and letters. -/
theorem redraw_test (h : Reported ν p P κ δ) (μ : Measure (Word A R × Ω)) [IsProbabilityMeasure μ]
    (t : ℕ) (hi : i ∈ T) (hT : T ⊆ box R) (y : Word A R) (σ : Ω)
    {F : Ω → ℝ} (hF : Test F 1) (hs : DependsOn F (tile 0 L i : Set Site)) :
    (∫ τ, stepRatio P μ t T i y y τ * F τ ∂(resample P y T σ).toMeasure) =
      ∫ q, ∫ τ, F τ ∂(resample P q.1 T q.2).toMeasure ∂completion μ L t T i (y,σ) := by
  let V := tile 0 L i
  let K := completion μ L t T i (y,σ)
  have : IsProbabilityMeasure (reference 2 V) := by unfold reference; infer_instance
  have hf : IsBoundedObservable F := ⟨hF.1,1,hF.2⟩
  have hl (a b : Ω) (hab : ∀ w, index 0 L w ∉ T.erase i → a w = b w) : F a = F b :=
    hs fun w hw => hab w fun hm => (mem_erase.mp hm).1 (Block.mem_tile.mp hw)
  have he (τ : Ω) (ξ : Pattern 2 V) : F (fillRegion V τ ξ) = F (fillRegion V σ ξ) :=
    hs fun w hw => by simp only [fillRegion,dite_eq_left (show w ∈ V from hw)]
  obtain ⟨_,_,b,hb⟩ := density_bounds h.positive h.floor h.one T i
  let g (q : Word A R × Ω) (ξ : Pattern 2 V) := cellDensity P T i q ξ * F (fillRegion V σ ξ)
  have hg : Test (Function.uncurry g) (b*1) := (cellDensity_test (R := R) fun x => (hb x).1).mul
    (hF.comp ((continuous_fill V σ).measurable.comp measurable_snd))
  rw [redraw_ratio h μ t hi hT y y σ hf hl]
  refine Eq.trans (integral_congr_ae (.of_forall fun ξ => ?_))
    ((integral_integral_swap (f := g) (hg.integrable (K.prod (reference 2 V)))).symm.trans ?_)
  · change localDensity P μ t T i y (fillRegion V σ ξ) * _ = _
    rw [localDensity_fill P μ t hi]
    exact (integral_mul_const _ _).symm
  refine integral_congr_ae (.of_forall fun q => ?_)
  dsimp only
  rw [← density_resample P q.1 hT hi hf hl q.2]
  exact integral_congr_ae (.of_forall fun ξ => congrArg (cellDensity P T i q ξ * ·) (he q.2 ξ).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial
end
