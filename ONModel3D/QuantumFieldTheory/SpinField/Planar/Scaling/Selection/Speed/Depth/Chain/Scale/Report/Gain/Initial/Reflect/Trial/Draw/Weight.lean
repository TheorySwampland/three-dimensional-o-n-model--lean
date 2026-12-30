module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Draw.Update
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount

/-! The density on an initial segment is a product of local replacements
of the true step densities. The product before the last step is constant
on all cells still to be filled. -/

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

/-- One factor for each cell already updated. -/
def stageRatio (P : Sensor A 0 L) (μ : Measure (Word A R × Ω)) [IsProbabilityMeasure μ]
    (u t : ℕ) (S : Finset Site) (y z : Word A R) (σ : Ω) : ℝ :=
  ∏ i ∈ S, stepRatio P μ t (future R u t i) i y z σ

theorem stageRatio_empty (P : Sensor A 0 L) (μ : Measure (Word A R × Ω)) [IsProbabilityMeasure μ]
    (u t : ℕ) (y z : Word A R) (σ : Ω) : stageRatio P μ u t ∅ y z σ = 1 := prod_empty

theorem stageRatio_pos (h : Reported ν p P κ δ) (μ : Measure (Word A R × Ω)) [IsProbabilityMeasure μ]
    (u t : ℕ) (S : Finset Site) (y z : Word A R) (σ : Ω) : 0 < stageRatio P μ u t S y z σ := by
  refine prod_pos fun i _ => ?_
  obtain ⟨_,hB⟩ := stepRatio_bounds h μ t (future R u t i) i
  exact (hB y z).2 σ

theorem stageRatio_bounded (h : Reported ν p P κ δ) (μ : Measure (Word A R × Ω)) [IsProbabilityMeasure μ]
    (u t : ℕ) (S : Finset Site) (y z : Word A R) : IsBoundedObservable (stageRatio P μ u t S y z) := by
  choose B hB using fun i => stepRatio_bounds h μ t (future R u t i) i
  refine ⟨Finset.measurable_fun_prod S fun i _ => (hB i y z).1.1,∏ i ∈ S, B i,fun σ => ?_⟩
  rw [stageRatio,abs_prod]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => (hB i y z).1.2 σ

theorem stageRatio_split (P : Sensor A 0 L) (μ : Measure (Word A R × Ω)) [IsProbabilityMeasure μ]
    (u t : ℕ) (hi : i ∈ S) (y z : Word A R) (σ : Ω) :
    stageRatio P μ u t S y z σ =
      stepRatio P μ t (future R u t i) i y z σ * stageRatio P μ u t (S.erase i) y z σ :=
  (mul_prod_erase S _ hi).symm

theorem stageRatio_earlier (P : Sensor A 0 L) (μ : Measure (Word A R × Ω)) [IsProbabilityMeasure μ]
    {u t : ℕ} (he : ∀ j ∈ S, rank u t j < rank u t i) (y z : Word A R) {σ τ : Ω}
    (hs : ∀ w, index 0 L w ∉ future R u t i → σ w = τ w) :
    stageRatio P μ u t S y z σ = stageRatio P μ u t S y z τ := by
  refine prod_congr rfl fun j hj => stepRatio_congr P μ t y z fun w hw => hs w fun hv => hw ?_
  exact mem_future_erase.mpr ⟨(mem_future.mp hv).1,(he j hj).trans_le (mem_future.mp hv).2⟩

/-- A test of the revealed cells and the exterior. -/
def Past (L u : ℕ) (S : Finset Site) (F : Ω → ℝ) : Prop :=
  ∀ σ τ, (∀ w, index 0 L w ∉ box u \ S → σ w = τ w) → F σ = F τ

theorem Past.full (L u : ℕ) (F : Ω → ℝ) : Past L u (box u) F :=
  fun σ τ hs => congrArg F (funext fun w => hs w (by simp))

theorem Past.erase {F : Ω → ℝ} (hs : Past L u S F)
    (P : Sensor A 0 L) (μ : Measure (Word A R × Ω)) [IsProbabilityMeasure μ] (y : Word A R)
    (hi : i ∈ future R u t i) (he : (future R u t i).erase i = box u \ S) :
    Past L u (S.erase i) (cellMean P μ t (future R u t i) i y F) := by
  intro σ τ hx
  have h₁ (w : Site) (hw : index 0 L w ∉ future R u t i) : σ w = τ w := by
    refine hx w fun hg => ?_
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hg
    by_cases hwi : index 0 L w = i
    · exact hw (hwi.symm ▸ hi)
    exact hw ((mem_erase.mp (he.symm ▸ mem_sdiff.mpr ⟨ha,fun hc => hb (mem_erase.mpr ⟨hwi,hc⟩)⟩)).2)
  refine cellMean_eq P μ hi (key_eq (fun _ _ => rfl) (fun w hw => h₁ w (mem_sdiff.mp hw).2)) ?_
  intro ξ
  refine hs _ _ fun w hw => ?_
  by_cases hw' : w ∈ tile 0 L i
  · simp only [fillRegion,dite_eq_left hw']
  have ht : index 0 L w ∉ future R u t i := fun h => hw
    (he ▸ mem_erase.mpr ⟨mt Block.mem_tile.mpr hw',h⟩)
  simp only [fillRegion,dite_eq_right hw',h₁ w ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial
end
