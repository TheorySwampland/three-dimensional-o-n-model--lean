module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Real.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Cylinder

/-! Analyticity of the actual slot and its branch suffices uniformly for all finite cylinder tests. -/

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
    {g : κ → (ι → ℝ) → ℝ}

variable {m : ℕ} {K : Channel m A} {U : Reader A}
    {M : (ι → ℝ) → SpinTest 2 → ℝ}

open Letter.Period.Magnetic.Cylinder (cylinder observation)
open Network.Flow (Wide)
open Network.Flow.Slot (Mass)

variable {κ' : Type} {F₀ : Network.Flow.Frame κ'} {u : ℝ} {η : Wide} {o : F₀.Tables}
    {B : Network.Table.Map F₀.Tone → A → Mass F₀ u} {y : (ι → ℝ) → Network.Table.Map F₀.Tone}
    (hA : 1 ≤ F₀.protect) (hp : 0 < u) (hu : u < 1/2)

local notation "view₀" => fun z => cylinder hA hp hu η o (y z) (B (y z))

theorem TableData.cylinder_tests (h : TableData F P c Z)
    (hi : Letter.Stationary.Generates (fun i => complexSeries ι (F i)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0) (hz : ∀ i, MvPowerSeries.constantCoeff (F i) = 0)
    (hy : AnalyticAt ℝ y 0) (hB : AnalyticAt ℝ B (y 0))
    (he : ∀ M, ∀ t : Letter.Pattern A,
      sample F M (fun z => observation hA hp hu η o B t (y z)) = Word.Profile.reduce F M (P t))
    (hf : ∀ᶠ x in 𝓝[{x : ι → ℝ | (fun i => g i x) = 0}] 0,
      Letter.Stationary.FiniteAt K U (M x) (cylinder hA hp hu η o (y x) (B (y x)))) :
    Prepare.Tests (fun z : X => fun i => g i (b.equivFunL z))
      (fun z => Letter.Stationary.FiniteAt K U (M (b.equivFunL z)) (table b c Z z)) := by
  refine h.tested (H := view₀) hi hg hz ?_ he hf
  filter_upwards [hy.eventually_analyticAt,hy.continuousAt.tendsto.eventually hB.eventually_analyticAt]
    with x hx hb t
  obtain ⟨_,_,_,_,ht⟩ := Letter.Period.Magnetic.Cylinder.geometric hA hp hu η o hb
  exact (ht t).analytic.comp hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Trace
end
