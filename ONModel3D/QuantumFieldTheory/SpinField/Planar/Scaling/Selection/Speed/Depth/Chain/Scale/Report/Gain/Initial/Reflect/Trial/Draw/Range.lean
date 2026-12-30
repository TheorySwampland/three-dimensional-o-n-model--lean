module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Draw.Law

/-! The dependence cone is preserved by backward evaluation of
a local observable. In a window contained in the interior, the initial
spins become immaterial. -/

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

/-- The spins that may influence a test at v. -/
def ConeRead (L u t m : ℕ) (v : Site) (F : Ω → ℝ) : Prop :=
  ∀ σ τ, (∀ w, index 0 L w ∈ cone u t m v → σ w = τ w) → F σ = F τ

theorem ConeRead.fixed {F : Ω → ℝ} (hs : ConeRead L u t m v F)
    (h : Reported ν p P κ δ) (μ : Measure (Word A R × Ω)) [IsProbabilityMeasure μ]
    (hi : i ∈ box R) (hc : i ∉ cone u t m v) (x : Word A R) :
    cellMean P μ t (future R u t i) i x F = F := by
  refine cellMean_fixed h μ t (self_future u t hi) x fun σ τ hστ => ?_
  exact hs σ τ fun w hw => hστ w fun he => hc (he ▸ hw)

theorem ConeRead.cell {F : Ω → ℝ} (hs : ConeRead L u t m v F)
    (h : Reported ν p P κ δ) (μ : Measure (Word A R × Ω)) [IsProbabilityMeasure μ]
    (hi : i ∈ box R) (hiu : i ∈ box u) (hw : move v (box m) ⊆ box R)
    {x y : Word A R} (hx : ∀ j ∈ move v (box m), Carrier.extend x j = Carrier.extend y j)
    {σ τ : Ω} (hστ : ∀ w, index 0 L w ∈ cone u t m v → σ w = τ w) :
    cellMean P μ t (future R u t i) i x F σ = cellMean P μ t (future R u t i) i y F τ := by
  by_cases hc : i ∈ cone u t m v
  · refine cellMean_eq P μ (self_future u t hi)
      (key_eq (fun j hj => hx j (cone_letter hiu hc hj)) ?_) ?_
    · intro w hw'
      obtain ⟨ha,hb⟩ := mem_sdiff.mp hw'
      exact hστ w (cone_past hiu hc ha (lt_of_not_ge fun he =>
        hb (mem_future.mpr ⟨hw (cone_letter hiu hc ha),he⟩)))
    intro ξ
    refine hs _ _ fun w hw' => ?_
    by_cases hwi : w ∈ tile 0 L i
    · simp only [fillRegion,dite_eq_left hwi]
    simp only [fillRegion,dite_eq_right hwi,hστ w hw']
  rw [hs.fixed h μ hi hc x,hs.fixed h μ hi hc y]
  exact hs σ τ hστ

theorem ConeRead.start {F : Ω → ℝ} (hs : ConeRead L u t m v F)
    (hp : Past L u ∅ F) (hw : move v (box m) ⊆ box u) (σ τ : Ω) : F σ = F τ := by
  refine Eq.trans (b := F (overwrite 0 L (box u) σ τ)) (hs _ _ fun w h => ?_) (hp _ _ fun w h => ?_)
  · exact (ite_eq_left (hw (cone_inside h))).symm
  exact ite_eq_right (fun h' => h (mem_sdiff.mpr ⟨h',notMem_empty _⟩))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial
end
