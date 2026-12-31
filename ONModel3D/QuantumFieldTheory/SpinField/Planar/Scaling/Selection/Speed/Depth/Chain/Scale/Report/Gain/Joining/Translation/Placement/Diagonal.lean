module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Deviation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choosing the terminal lattice visit after fixing the depth permits comparison with each fixed restart on all subsequent visits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement

open MeasureTheory Filter Reference
open Critical
open QFTInfra.Foundation (Point)
open UniqueCFT.Report (Law)
open Recovery.Smooth.Exterior
open Meet.Restart (Tight)
open scoped Classical Topology


variable {A I : Type} [Fintype A] {U : Reader A}
open Recovery.Smooth.Exterior.Ball (Compact read values measurable_values)

open Carrier.Spin.Joint (FiniteReader)
open Selection.Letter.Packet.Field (origin probability)
open Recovery.Separation.Transfer (Square Vanishes)
open Recovery.Plane (Realization)
variable {Ξ Ω : Type} [MeasurableSpace Ξ] [MeasurableSpace Ω]
    {ρ : Measure Ξ} {ν : Measure Ω} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    {μ : FieldLaw 2} {S : Set (Point 2)} {π : ℕ → Ξ → Ω} {G : Ξ → Field 2}
    {F : ℕ → Ω → Field 2} {D : Field 2 → Field 2}

variable {q : Sequence μ U} {d : Cell μ U S}
    {L : ℕ → Ω → Law A} {k : ℕ → ℕ} {ε : ℕ → ℝ}

omit [IsProbabilityMeasure ν] in
theorem diagonal (hk : Tendsto k atTop atTop) (he : Tendsto ε atTop (𝓝 0))
    (hc : ∀ᶠ i in atTop, Checked ν (F i) D q d (k i) (ε i))
    (hl : ∀ᶠ i in atTop, ∀ σ, L i σ = q.read d (k i) (D (F i σ))) :
    Restarts ν F D q d L := by
  intro x
  refine ⟨fun j => q.deviation d x j + 1/(j+1:ℝ),?_,fun j => ?_⟩
  · simpa only [add_zero] using (q.deviation_limit d x).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hu := ((q.deviation_limit d x).comp hk).add he
  rw [zero_add] at hu
  filter_upwards [hc,hl,hk.eventually (eventually_ge_atTop j),
    hu.eventually_le_const (by positivity : (0:ℝ) < 1/(j+1:ℝ))] with i hi hh hj hb
  simp only [hh]
  refine (hi j hj x).trans ?_
  change q.deviation d x (k i) + ε i ≤ _ at hb
  linarith only [hb,q.pair_le d x (k i) j]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement
end
