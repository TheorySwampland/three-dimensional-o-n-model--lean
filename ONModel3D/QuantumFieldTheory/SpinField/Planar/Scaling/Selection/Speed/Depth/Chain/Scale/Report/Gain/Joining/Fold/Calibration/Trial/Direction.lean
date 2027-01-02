module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Real.Direction

/-! Transfer one disclosing history to the full stationary germ by testing each analytic lift uniformly over its unit directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment

open Filter Residue
open scoped Topology

variable {X κ ι : Type} [Fintype κ] [Fintype ι] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {φ : X → κ → ℝ} {π : (ι → ℝ) → X} {P : X → Prop}

abbrev Direction (φ : X → κ → ℝ) (π : (ι → ℝ) → X) :=
  {v : ι → ℝ // ‖v‖ ≤ 1 ∧ ∀ᶠ t : ℝ in 𝓝 0, φ (π (t • v)) = 0}

theorem Direction.near (ha : ∀ i, AnalyticAt ℝ (fun z => φ z i) 0)
    (hπ : AnalyticAt ℝ π 0) (hz : π 0 = 0)
    (hp : ∀ᶠ z in 𝓝[{z | φ z = 0}] (0:X), P z) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ v : Direction φ π, P (π (t • v.val)) := by
  have h := Prepare.Tests.of_near (h := φ) (P := P) (AnalyticAt.pi ha)
    (eventually_nhdsWithin_iff.mp hp) π hπ hz
  filter_upwards [h] with t ht v
  simpa only [zero_add] using ht v.val v.property.1 (by simpa only [zero_add] using v.property.2)

theorem Direction.lift (ha : ∀ i, AnalyticAt ℝ (fun z => φ z i) 0) (h₀ : φ 0 = 0)
    (hp : ∀ {ι : Type} [Fintype ι] (π : (ι → ℝ) → X), AnalyticAt ℝ π 0 → π 0 = 0 →
      ∀ᶠ t : ℝ in 𝓝 0, ∀ v : Direction φ π, P (π (t • v.val))) :
    ∀ᶠ z in 𝓝[{z | φ z = 0}] (0:X), P z := by
  refine eventually_nhdsWithin_iff.mpr (Prepare.near_zero ha h₀ ?_)
  intro ι hι π hπ hz
  filter_upwards [hp π hπ hz] with t ht v hv he
  simp only [zero_add] at he ⊢
  exact ht ⟨v,hv,he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
