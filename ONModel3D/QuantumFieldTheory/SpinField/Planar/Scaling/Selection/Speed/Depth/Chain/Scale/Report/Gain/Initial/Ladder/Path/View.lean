module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Path.Upper
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Path.Lift

/-! The switch on the smaller common cube. Only the
joint report on that cube is compared with an independent pair.
The raw input test needs just twenty-seven fine letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Path

open MeasureTheory StatisticalMechanics NonGaussian
open Recovery.Letter (Sensor Word)
open Recovery.Letter.Piece (Heights Row)
open Recovery.Letter.Quantize (Plan)
open Recovery.Layer.Band.Tree (combine grouped)
open Carrier.Tier (mix Masks)
open UniqueCFT.Report (Law)
open Ladder.Cross (Layout Ready Outer)
open Degrade (span)
open scoped Classical

variable {A F H B Z : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [Fintype F] [Fintype H] [MeasurableSpace H] [MeasurableSingletonClass H]
    {l n M N j q r : ℕ} {m ε : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {T : Plan H (volume : Measure (Heights q))} {X : Layout ν ε q r m}
    {P : Sensor F 0 l}
    [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]

open Lookup.Single (Near)

structure View (X : Layout ν ε q r m) (T : Plan H (volume : Measure (Heights q)))
    (P : Sensor F 0 l) (Q : Sensor A 0 l) (N : ℕ)
    (J : Word F (span 1 N) → Law (T.Alphabet (Row q r × Fin 2)))
    (V : Series F A 1) (W : Series A A 1) : Prop where
  size : X.D.test.N ≤ l
  physical : Tests ν q r m X.D.test.τ Q W N
  base : Masks (grouped P 1) (row Q (W.read 0)) X.middle.need
  tag : Near X.upper.δ (row P J) (Draw.grid T ν 0 (combine (span 1 N) l) r m)
  local_pair : ∀ i (hi : i ≤ N), Near X.upper.δ (row P (pair J (V.tier N i hi)))
    ((Draw.grid T ν 0 (combine (span 1 N) l) r m).pair (row Q (W.tier N i hi)))

variable {Q : Sensor A 0 l} {J : Word F (span 1 N) → Law (T.Alphabet (Row q r × Fin 2))}
    {V : Series F A 1} {W : Series A A 1} [Nonempty (T.Alphabet (Row q r × Fin 2))]

set_option synthInstance.maxSize 512 in
theorem View.first (d : View X T P Q N J V W)
    (hν : IsFreeBoundaryState betaChi ν) (ht : Ready X T)
    (hj : X.narrow.depth + X.middle.W.start ≤ N) :
    Masks (grouped P (span 1 N)) (row P (pair J (V.tier N 0 (Nat.zero_le _)))) X.top.need := by
  intro S
  refine X.upper.choice (Survey.close (Near.refl _ X.upper.positive.le))
    (Survey.close (d.local_pair 0 (Nat.zero_le _))) S ?_
  rw [Series.read_tier]
  let a := (T.partition (Row q r × Fin 2)).law (F := 0) measurable_const
  exact (enter _ _ _ a S).everywhere
    (enter_outer X.narrow hν ht.middle hj (enclose 1 N 0 (Nat.zero_le _)) d.base S a)

set_option synthInstance.maxSize 512 in
theorem View.switch (d : View X T P Q N J V W)
    (hν : IsFreeBoundaryState betaChi ν) (ht : Ready X T) (i : ℕ) (hi : i < N) :
    Masks (row P (pair J (V.tier N i hi.le))) (row P (pair J (V.tier N (i+1) hi))) X.top.need := by
  intro S
  refine X.upper.choice (Survey.close (d.local_pair i hi.le))
    (Survey.close (d.local_pair (i+1) hi)) S ?_
  exact (common _ _ _ S).everywhere
    ((d.physical.adjacent hν ht.grid d.size i hi S).mono X.middle_le)

set_option synthInstance.maxSize 512 in
theorem View.last (d : View X T P Q N J V W) (ht : Ready X T) :
    Masks (row P (pair J (V.tier N N le_rfl))) (row P J) X.top.need := by
  intro S
  refine X.upper.choice (Survey.close (d.local_pair N le_rfl)) (Survey.close d.tag) S ?_
  exact (d.physical.terminal ht.grid d.size S).mono X.middle_le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Path
end
