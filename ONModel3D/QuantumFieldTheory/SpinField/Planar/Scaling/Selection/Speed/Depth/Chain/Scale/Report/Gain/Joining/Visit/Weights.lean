module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Tables
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Test.Sample

/-! Keep the norm, tail and moment prices together with the
analytic table that supplies the stationary cylinder probabilities. -/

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

structure TableData (F : ι → MvPowerSeries ι ℝ) (P : Letter.Pattern A → MvPowerSeries ι ℝ)
    (c : Letter.Pattern A → ℝ) (Z : (ι → ℝ) → Nearby.TableSpace A) : Prop where
  positive : ∀ x, 0 < c x
  small : ∀ x, c x ≤ 1
  control : ∀ x, c x * ‖(Actual.Test.tests A).word x.1 x.2‖ ≤ 1
  tail : Tendsto (fun x => c x * ‖(Actual.Test.tests A).word x.1 x.2‖) cofinite (𝓝 0)
  price : Actual.Priced c
  analytic : AnalyticAt ℝ Z 0
  agrees : ∀ x, complexSeries ι (MvPowerSeries.C (c x) * P x) - scalar (fun z => Z z x) ∈
    forceIdeal (fun i => complexSeries ι (F i))

variable [FiniteDimensional ℝ X] {κ : Type} [Fintype κ] {g : κ → (ι → ℝ) → ℝ}
    {U : Reader A} {M : X → SpinTest 2 → ℝ}

open Letter.Period (StationaryCoordinates)

theorem TableData.family {F : ι → MvPowerSeries ι ℝ} (a : StationaryCoordinates K b P q F)
    (h : TableData a.drift (MvPowerSeries.subst a.inverse ∘ P) c Z)
    (hi : Letter.Stationary.Generates (Letter.Experiment.drift K b a.detector
      (MvPowerSeries.subst a.inverse ∘ P)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0)
    (hp : Prepare.Tests (fun z : X => fun i => g i (b.equivFunL z))
      (fun z => Letter.Stationary.FiniteAt K U (M z) (table b c Z z))) :
    ∃ Φ : Family K a.detector (fun z : X => fun i => g i (b.equivFunL z))
      (fun _ => U) (Reference.line ∘ M) (table b c Z), Φ.letter 0 = q :=
  near_family a.experiment h.positive h.analytic h.agrees a.offset a.detected hi hg hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Trace
end
