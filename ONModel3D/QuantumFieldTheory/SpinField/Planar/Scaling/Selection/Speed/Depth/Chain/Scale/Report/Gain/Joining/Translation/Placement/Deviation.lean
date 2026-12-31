module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Transfer
import Mathlib.Tactic.Linarith

/-! The true error of a finite restart is the deviation from the limiting reader on the same compact test record. -/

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

namespace Sequence

variable (q d)

def deviation (x : A) (k : ℕ) :=
  ∫ ω, |(q.read d k ω).mass x - (d.reader.law ω).mass x| ∂μ.toMeasure

def pair (x : A) (k j : ℕ) :=
  ∫ ω, |(q.read d k ω).mass x - (q.read d j ω).mass x| ∂μ.toMeasure

theorem deviation_limit (x : A) : Tendsto (q.deviation d x) atTop (𝓝 0) :=
  (q.square d (MeasurePreserving.id μ.toMeasure) x).vanishes.2

theorem pair_le (x : A) (k j : ℕ) :
    q.pair d x k j ≤ q.deviation d x k + q.deviation d x j := by
  have hs := q.square d (MeasurePreserving.id μ.toMeasure) x
  have hi := hs.vanishes.1
  simp only [id_eq] at hi
  have hh (i : ℕ) : Integrable (fun ω => |(q.read d i ω).mass x -
      (d.reader.law ω).mass x|) μ.toMeasure := (hi i).abs
  rw [pair,deviation,deviation,← integral_add (hh k) (hh j)]
  refine integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) ((hh k).add (hh j))
    (.of_forall fun ω => ?_)
  exact abs_sub_le _ ((d.reader.law ω).mass x) _ |>.trans_eq
    (congrArg (_ + ·) (abs_sub_comm _ _))

end Sequence

def Checked (ν : Measure Ω) (F : Ω → Field 2) (D : Field 2 → Field 2)
    (q : Sequence μ U) (d : Cell μ U S) (k : ℕ) (ε : ℝ) :=
  ∀ j ≤ k, ∀ x : A, (∫ σ, |(q.read d k (D (F σ))).mass x -
    (q.read d j (D (F σ))).mass x| ∂ν) ≤ q.pair d x k j + ε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement
end
