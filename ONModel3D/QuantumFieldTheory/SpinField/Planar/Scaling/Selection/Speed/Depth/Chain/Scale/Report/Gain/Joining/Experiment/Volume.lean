module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Tilt

/-! Assemble the ordered spin trial and its calibrated readouts without
requiring spatial homogeneity at any finite size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter MeasureTheory Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (child)
open Growth.Private (Volume)
open Joining.Shield.Frontier (Ordered)
open scoped Classical Topology

variable {B U : Type} [Fintype B] [Fintype U] {m i N : ℕ}

variable [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    {L : Layout m}

open StatisticalMechanics NonGaussian

namespace Rows

variable (r : Rows L B) (t : Balance.Track B ρ J b G)

variable (p : Prices L B) {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν)

def volume : Volume ν B U m where
  region := L.region
  index := L.Index
  letter := L.letter B U
  book := r.book t
  rows := r.rows t
  left := (1/2:ℝ)^L.leaf.card
  right := (3/2:ℝ)^L.leaf.card
  tilt := p.tilt
  start := 1
  known _ _ _ he := congrArg p.value (input_eq he)
  input := L.input
  prior _ _ he := input_eq he
  atom := L.atom 0
  level i := i + 2
  first := by decide
  order _ _ h := Nat.add_le_add_right h _
  observe i x := b ∘ L.atom i x
  past i _ _ h := congrArg (b ∘ ·) (atom_eq (i := i) h)
  rules := r.rule
  free := hν

def record (i : ℕ) (w : (r.volume t p hν).State) := L.atom (i+1) w

theorem factor (η : Pattern 2 L.region) (x : L.State B U) :
    (r.volume t p hν).tilt.factor (η,x) = p.value (L.input x) := rfl

end Rows

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
