module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Center

/-! The zero set uses one analytic table on a whole neighborhood,
even though individual pattern probabilities have different weights. -/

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

open BoundedContinuousFunction

omit [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A]
    [BorelSpace A] [DecidableEq ι] in
theorem analytic_columns (b : Basis ι ℝ X) (c : Letter.Pattern A → ℝ)
    (hZ : AnalyticAt ℝ Z 0) :
    ∀ᶠ x in 𝓝 0, ∀ t : Letter.Pattern A, AnalyticAt ℝ (fun y => table b c Z y t.1 t.2) x := by
  have h := hZ.comp_of_eq (b.equivFunL.toContinuousLinearMap.analyticAt 0) (map_zero _)
  filter_upwards [h.eventually_analyticAt] with x hx t
  let L : Nearby.TableSpace A →L[ℝ] ℝ := (c t)⁻¹ • evalCLM ℝ t
  have hL (T : Nearby.TableSpace A) : L T = T t / c t := by
    change (c t)⁻¹ * T t = T t / c t
    rw [div_eq_mul_inv,mul_comm]
  have hh := (L.analyticAt _).comp hx
  change AnalyticAt ℝ (fun y => L (Z (b.equivFunL y))) x at hh
  simpa only [hL,table] using hh

variable [FiniteDimensional ℝ X] {κ : Type} [Fintype κ] {g : κ → (ι → ℝ) → ℝ}
    {U : Reader A} {M : X → SpinTest 2 → ℝ}

theorem near_family (e : Letter.Experiment K b D P q)
    (hc : ∀ x, 0 < c x) (hZ : AnalyticAt ℝ Z 0)
    (hI : ∀ x, complexSeries ι (MvPowerSeries.C (c x) * P x) - scalar (fun z => Z z x) ∈
      forceIdeal (Letter.Experiment.drift K b D P))
    (t : ι → ℝ) (hx : ∀ i, Letter.column b D _ P i = MvPowerSeries.C (t i) + MvPowerSeries.X i)
    (hi : Letter.Stationary.Generates (Letter.Experiment.drift K b D P) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0)
    (hp : Prepare.Tests (fun z : X => fun i => g i (b.equivFunL z))
      (fun z => Letter.Stationary.FiniteAt K U (M z) (table b c Z z))) :
    ∃ Φ : Family K D (fun z : X => fun i => g i (b.equivFunL z))
      (fun _ => U) (Reference.line ∘ M) (table b c Z), Φ.letter 0 = q := by
  obtain ⟨Φ⟩ := Letter.Stationary.family (U := fun _ => U) (M := M)
    e t hx hi hg (recognizes b hc hZ hI) (analytic_columns b c hZ) hp
  exact ⟨Φ,entries_injective (Φ.base.letter.table.trans (table_at_zero e hc hI))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Trace
end
