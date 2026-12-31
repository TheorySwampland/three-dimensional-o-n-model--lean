module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Shared
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Limit

/-! The center and the limit refer to the same field probability.
Only individual source derivatives along the real zero set are
required to vary continuously. -/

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

variable {H : Type} [NormedAddCommGroup H] {h₀ : X → H}
    {T : X → Reference.Table A}

omit [Nonempty A] [FiniteDimensional ℝ X] in
theorem field_convergence (Φ : Family K D h₀ (fun _ => U) (Reference.line ∘ M) T)
    (hQ : Reference.Generates (Reference.line (M 0)) (normalizedLaw Q))
    (h : ∀ᶠ z in (𝓝[{x | h₀ x = 0}] (0:X)), Physical Q p C (Reference.line (M z)) (Φ.field z) (k z) (δ z))
    (hm : ∀ f r, ContinuousWithinAt
      (fun z => iteratedDeriv r (Reference.line (M z) f) 0) {x | h₀ x = 0} 0) :
    Φ.field 0 = normalizedLaw Q ∧ Tendsto Φ.field (𝓝[{x | h₀ x = 0}] (0:X)) (𝓝 (normalizedLaw Q)) := by
  refine ⟨Φ.base.magnetic.unique hQ,?_⟩
  refine Chain.Scale.Report.Gain.Joining.Spherical.field_limit
    (Z := Reference.line ∘ M) (Q := normalizedLaw Q) (p := p) (C := C) hQ ?_ hm
  filter_upwards [h,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds (0:X) Φ.positive)] with z h' hz hr
  exact ⟨(Φ.realizes z (by simpa using hr) hz).magnetic,h'.experiment⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Trace
end
