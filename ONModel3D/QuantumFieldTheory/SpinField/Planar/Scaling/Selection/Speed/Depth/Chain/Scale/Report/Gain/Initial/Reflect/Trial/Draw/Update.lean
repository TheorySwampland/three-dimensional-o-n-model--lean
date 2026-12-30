module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Local.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Order.Stage
import Mathlib.MeasureTheory.Integral.Prod

/-! The local update of a cell on bounded observables. An observable
which does not use the updated cell keeps exactly its value. -/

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

/-- Read a test after replacing the spins of cell i using the nearby
letters and earlier spins. -/
def cellMean (P : Sensor A 0 L) (μ : Measure (Word A R × Ω)) [IsProbabilityMeasure μ]
    (t : ℕ) (T : Finset Site) (i : Site) (y : Word A R) (F : Ω → ℝ) (σ : Ω) : ℝ :=
  ∫ ξ, localDensity P μ t T i y (fillRegion (tile 0 L i) σ ξ) * F (fillRegion (tile 0 L i) σ ξ)
      ∂reference 2 (tile 0 L i)

private theorem fill_bounded (V : Finset Site) {G : Ω → ℝ} (hG : IsBoundedObservable G) :
    IsBoundedObservable (fun σ => ∫ ξ, G (fillRegion V σ ξ) ∂reference 2 V) := by
  obtain ⟨B,hB⟩ := hG.2
  have : IsProbabilityMeasure (reference 2 V) := by unfold reference; infer_instance
  have ht : Test G B := ⟨hG.1,hB⟩
  refine ⟨?_,B,fun σ => (ht.comp (continuous_fill V σ).measurable).mean _⟩
  have hm : Measurable (Function.uncurry (fun (σ : Ω) (ξ : Pattern 2 V) => G (fillRegion V σ ξ))) :=
    ht.1.comp (continuous_fillRegion V).measurable
  exact (hm.stronglyMeasurable.integral_prod_right (ν := reference 2 V)).measurable

theorem cellMean_bounded (h : Reported ν p P κ δ) (μ : Measure (Word A R × Ω)) [IsProbabilityMeasure μ]
    (t : ℕ) (T : Finset Site) (i : Site) (y : Word A R) {F : Ω → ℝ} (hF : IsBoundedObservable F) :
    IsBoundedObservable (cellMean P μ t T i y F) := by
  obtain ⟨_,_,b,hb⟩ := localDensity_bounds μ t h.positive h.floor h.one T i
  have hg : IsBoundedObservable (localDensity P μ t T i y) := ⟨(hb y).1.1,b,(hb y).1.2⟩
  exact fill_bounded _ (hg.mul hF)

/-- A function of spins other than the current cell is fixed. -/
theorem cellMean_fixed (h : Reported ν p P κ δ) (μ : Measure (Word A R × Ω)) [IsProbabilityMeasure μ]
    (t : ℕ) (hi : i ∈ T) (y : Word A R) {F : Ω → ℝ}
    (hs : ∀ σ τ, (∀ w, index 0 L w ≠ i → σ w = τ w) → F σ = F τ) : cellMean P μ t T i y F = F := by
  funext σ
  have he (ξ) : F (fillRegion (tile 0 L i) σ ξ) = F σ :=
    hs _ _ fun w hw => dite_eq_right (mt Block.mem_tile.mp hw)
  simp only [cellMean,he]
  rw [integral_mul_const,localDensity_one μ t h.positive h.floor h.one hi,one_mul]

theorem cellMean_eq (P : Sensor A 0 L) (μ : Measure (Word A R × Ω)) [IsProbabilityMeasure μ]
    {y z : Word A R} {σ τ : Ω} (hi : i ∈ T) (hkey : key L t T i (y,σ) = key L t T i (z,τ))
    {F : Ω → ℝ} (hs : ∀ ξ, F (fillRegion (tile 0 L i) σ ξ) = F (fillRegion (tile 0 L i) τ ξ)) :
    cellMean P μ t T i y F σ = cellMean P μ t T i z F τ := by
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  dsimp only
  rw [hs,localDensity_fill P μ t hi,localDensity_fill P μ t hi,completion_congr μ hkey]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial
end
