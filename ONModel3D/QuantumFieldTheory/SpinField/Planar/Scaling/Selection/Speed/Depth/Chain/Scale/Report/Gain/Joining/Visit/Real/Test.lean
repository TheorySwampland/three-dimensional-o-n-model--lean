module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Real.Visible
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Real.Direction

/-! The measured branch on the stationary locus supplies every directional test for the weighted table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Trace

open BoundedContinuousFunction Filter Module Reference
open Chain.Scale Residue
open UniqueCFT.Rigidity.Arc (complexSeries)
open Letter.Period.Magnetic.Germ (sample)
open Network.Flow.Grade (Realizes)
open scoped Topology Chain.Scale.Nearby

variable {A ι X κ : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A] [Fintype ι] [DecidableEq ι] [Fintype κ]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {b : Basis ι ℝ X} {F : ι → MvPowerSeries ι ℝ} {P : Letter.Pattern A → MvPowerSeries ι ℝ}
    {c : Letter.Pattern A → ℝ} {Z : (ι → ℝ) → Nearby.TableSpace A}
    {g : κ → (ι → ℝ) → ℝ} {H : (ι → ℝ) → Reference.Table A}

variable {m : ℕ} {K : Channel m A} {U : Reader A}
    {M : (ι → ℝ) → SpinTest 2 → ℝ}

theorem TableData.tested (h : TableData F P c Z)
    (hi : Letter.Stationary.Generates (fun i => complexSeries ι (F i)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0) (hz : ∀ i, MvPowerSeries.constantCoeff (F i) = 0)
    (ha : ∀ᶠ x in 𝓝 0, ∀ t : Letter.Pattern A, AnalyticAt ℝ (fun z => H z t.1 t.2) x)
    (he : ∀ M, ∀ t : Letter.Pattern A,
      sample F M (fun z => H z t.1 t.2) = Word.Profile.reduce F M (P t))
    (hf : ∀ᶠ x in 𝓝[{x : ι → ℝ | (fun i => g i x) = 0}] 0,
      Letter.Stationary.FiniteAt K U (M x) (H x)) :
    Prepare.Tests (fun z : X => fun i => g i (b.equivFunL z))
      (fun z => Letter.Stationary.FiniteAt K U (M (b.equivFunL z)) (table b c Z z)) := by
  have heq := h.visible (b := b) hi hg hz ha he
  intro ι₀ hι₀ π hπ h₀
  refine Prepare.Tests.of_near (κ := κ) (E := X) (h := fun z i => g i (b.equivFunL z))
    (P := fun z => Letter.Stationary.FiniteAt K U (M (b.equivFunL z)) (table b c Z z))
    (AnalyticAt.pi fun i =>
    (hg i).comp_of_eq (b.equivFunL.toContinuousLinearMap.analyticAt _) (map_zero _)) ?_ π hπ h₀
  have ht := b.equivFunL.continuous.tendsto' 0 0 (map_zero _)
  filter_upwards [heq,ht.eventually (eventually_nhdsWithin_iff.mp hf)] with z he' h₁ hv
  rw [he' hv]
  exact h₁ hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Trace
end
