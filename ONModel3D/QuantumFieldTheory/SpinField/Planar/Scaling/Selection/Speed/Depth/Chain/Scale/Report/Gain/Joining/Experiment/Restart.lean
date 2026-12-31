module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Rows
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Prices

/-! A deeper restart precedes the priced layer. The price bounds depend
only on the fixed set of priced cells, regardless of the restart depth. -/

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

variable {Z : Finset Site} {ν : ProbabilityMeasure (SpinConfiguration 2)}

namespace Rows

variable (r : Rows L B) (t : Balance.Track B ρ J b G)
    (p : PricesAt B m Z) (k : ℕ) (hν : IsFreeBoundaryState betaChi ν)

omit [Nonempty B] [Fintype B] [Fintype U] [MeasurableSpace B] [MeasurableSingletonClass B]
    [MeasurableSpace U] [MeasurableSingletonClass U] in
theorem word_eq {x y : L.State B U}
    (h : ∀ j, L.level j < k+2 → x j = y j) : L.word b k x = L.word b k y := by
  unfold Layout.word
  rw [atom_eq h]

def restart : Volume ν B U m where
  region := L.region
  index := L.Index
  letter := L.letter B U
  book := r.book t
  rows := r.rows t
  left := (1/2:ℝ)^Z.card
  right := (3/2:ℝ)^Z.card
  tilt := p.tilt L b k
  start := k+2
  known _ _ _ he := congrArg p.value (word_eq k he)
  input := L.word b k
  prior _ _ he := word_eq k he
  atom := L.atom (k+1)
  level i := k+1+i+2
  first := by omega
  order _ _ h := Nat.add_le_add_right (Nat.add_le_add_left h _) _
  observe i x := b ∘ L.atom (k+1+i) x
  past i _ _ h := congrArg (b ∘ ·) (atom_eq (i := k+1+i) h)
  rules i := r.rule (k+1+i)
  free := hν

end Rows

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
