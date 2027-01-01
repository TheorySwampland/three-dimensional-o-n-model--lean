module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Weights
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Symmetry.Law

/-! The analytic cylinder table and the physical field are read together on the common real zero set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Trace

open Filter MeasureTheory Module Reference
open Chain.Scale Residue
open UniqueCFT.Rigidity.Arc (complexSeries)
open scoped Topology Chain.Scale.Nearby

variable {A X ι : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : ℕ} {K : Channel m A} {D : Detector A X} {b : Basis ι ℝ X} {q : Letters A}
    {c : Letter.Pattern A → ℝ} {Z : (ι → ℝ) → Nearby.TableSpace A}
    {P : Letter.Pattern A → MvPowerSeries ι ℝ}

open Letter.Period (StationaryCoordinates)
open Critical
open Critical.Interaction (Kernel)
open Equator.Rigid (normalizedLaw)
open Chain.Scale.Report.Gain.Joining.Spherical (Physical SignedLaw)

variable [FiniteDimensional ℝ X] {κ : Type} [Fintype κ] {g : κ → (ι → ℝ) → ℝ}
    {U : Reader A} {M : X → SpinTest 2 → ℝ} {Q : FieldLaw 2}
    {k : X → Kernel 2} {δ : X → ℝ} {p : Seminorm ℝ (SpinTest 2)} {C : ℝ}
    {F : ι → MvPowerSeries ι ℝ}

theorem TableData.signed_family (a : StationaryCoordinates K b P q F)
    (h : TableData a.drift (MvPowerSeries.subst a.inverse ∘ P) c Z)
    (hi : Letter.Stationary.Generates (fun i => complexSeries ι (a.drift i)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0)
    (hp : Prepare.Tests (fun z : X => fun i => g i (b.equivFunL z))
      (fun z => Letter.Stationary.FiniteAt K U (M z) (table b c Z z)))
    (hr : ∀ᶠ z in 𝓝[{z : X | (fun i => g i (b.equivFunL z)) = 0}] 0,
      ∀ μ, Reference.Generates (Reference.line (M z)) μ →
        Physical Q p C (Reference.line (M z)) μ (k z) (δ z) ∧ SignedLaw μ) :
    let f₀ := fun z : X => fun i => g i (b.equivFunL z)
    ∃ Φ : Family K a.detector f₀ (fun _ => U) (Reference.line ∘ M) (table b c Z),
      Φ.letter 0 = q ∧ ∀ᶠ z in 𝓝[{x | f₀ x = 0}] (0:X),
        Reference.Generates (Reference.line (M z)) (Φ.field z) ∧
        Physical Q p C (Reference.line (M z)) (Φ.field z) (k z) (δ z) ∧
        SignedLaw (Φ.field z) := by
  intro f₀
  obtain ⟨Φ,hΦ⟩ := h.family a hi hg hp
  refine ⟨Φ,hΦ,?_⟩
  filter_upwards [self_mem_nhdsWithin,hr,mem_nhdsWithin_of_mem_nhds
    (Metric.closedBall_mem_nhds (0:X) Φ.positive)] with z hz hh hball
  have hμ := (Φ.realizes z (by simpa using hball) hz).magnetic
  exact ⟨hμ,hh _ hμ⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Trace
end
