module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Weights
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Positive

/-! Select the field and letters jointly. The physical tests are
read on the field of this family, hence no second choice of a
probability or a parameter ball is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Trace

open Filter MeasureTheory Module Reference
open Chain.Scale Residue
open UniqueCFT.Rigidity.Arc (complexSeries complexSeries_constant scalar scalar_zero)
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
open Chain.Scale.Report.Gain.Joining.Spherical (Physical)

variable [FiniteDimensional ℝ X] {κ : Type} [Fintype κ] {g : κ → (ι → ℝ) → ℝ}
    {U : Reader A} {M : X → SpinTest 2 → ℝ} {Q : FieldLaw 2}
    {k : X → Kernel 2} {δ : X → ℝ} {p : Seminorm ℝ (SpinTest 2)} {C : ℝ}
    {F : ι → MvPowerSeries ι ℝ}

theorem TableData.actual_family (a : StationaryCoordinates K b P q F)
    (h : TableData a.drift (MvPowerSeries.subst a.inverse ∘ P) c Z)
    (hi : Letter.Stationary.Generates (Letter.Experiment.drift K b a.detector
      (MvPowerSeries.subst a.inverse ∘ P)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0)
    (hp : Prepare.Tests (fun z : X => fun i => g i (b.equivFunL z))
      (fun z => Letter.Stationary.FiniteAt K U (M z) (table b c Z z) ∧
        ∀ μ, Reference.Generates (Reference.line (M z)) μ →
          Physical Q p C (Reference.line (M z)) μ (k z) (δ z) ∧ Interaction.OrthogonalLaw μ)) :
    let f₀ := fun z : X => fun i => g i (b.equivFunL z)
    ∃ Φ : Family K a.detector f₀ (fun _ => U) (Reference.line ∘ M) (table b c Z),
      Φ.letter 0 = q ∧ ∀ᶠ z in 𝓝[{x | f₀ x = 0}] (0:X),
        Reference.Generates (Reference.line (M z)) (Φ.field z) ∧
        Physical Q p C (Reference.line (M z)) (Φ.field z) (k z) (δ z) ∧
        Interaction.OrthogonalLaw (Φ.field z) := by
  intro f₀
  have ht : Prepare.Tests f₀
      (fun z => Letter.Stationary.FiniteAt K U (M z) (table b c Z z)) := by
    intro γ _ π ha hh
    filter_upwards [hp π ha hh] with t h' v hv he using (h' v hv he).1
  obtain ⟨Φ,hΦ⟩ := h.family a hi hg ht
  have ha (i : κ) : AnalyticAt ℝ (fun z => f₀ z i) 0 :=
    (hg i).comp_of_eq (b.equivFunL.toContinuousLinearMap.analyticAt _) (map_zero _)
  have hu := Prepare.near_zero ha Φ.center hp
  refine ⟨Φ,hΦ,?_⟩
  filter_upwards [self_mem_nhdsWithin,hu.filter_mono nhdsWithin_le_nhds,
    mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds (0:X) Φ.positive)] with z hz hh hr
  have hμ := (Φ.realizes z (by simpa using hr) hz).magnetic
  exact ⟨hμ,(hh hz).2 _ hμ⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Trace
end
