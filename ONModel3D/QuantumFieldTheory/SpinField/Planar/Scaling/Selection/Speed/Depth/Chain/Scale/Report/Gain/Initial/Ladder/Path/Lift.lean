module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Path.Common

/-! A long gap above a tested switch allows the enclosing
cube to carry the common main observation. At the entrance it is
carried only on the sites without full input words. -/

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
    {P : Sensor F 0 l} {Y : Sensor A 0 (combine n l)} {U : Word F n → Law A}

set_option synthInstance.maxSize 512 in
theorem enter_outer [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {R : Outer ε} (F' : R.Fits ν q r m) (hν : IsFreeBoundaryState betaChi ν)
    (hT : Split.Frozen T ν r m R.t.δ) (hj : F'.depth + R.W.start ≤ j)
    (h : combine (tri j) n = M) (hp : Masks (grouped P n) Y R.need)
    (S : Set Site) (a : Law (T.Alphabet (Row q r × Fin 2))) :
    Everywhere ((masked (Draw.grid T ν 0 (combine M l) r m) a Sᶜ).pair
      (mix (grouped P M) (grouping h Y) S)) ε := by
  exact ((Same.refl _).pair ((same_input P h).choice (Same.refl _) S)).everywhere
    (outside F' hν hT hj h hp Sᶜ S a)

variable [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] [Nonempty B]
    {K : Word F M → Law B}

set_option synthInstance.maxSize 512 in
theorem first_outer [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
    (hν : IsFreeBoundaryState betaChi ν) (ht : Ready X T)
    (hj : X.wide.depth + X.top.W.start ≤ j)
    (hs : Shows X.root.δ (grouped P M) K (Draw.grid T ν 0 (combine M l) r m))
    (h : combine (tri j) n = M) (hp : Masks (grouped P n) (row P U) X.top.need) :
    Masks (grouped P M) (Carrier.Tier.pair (grouped P M) K (stack h U)) ε := by
  let a := (T.partition (Row q r × Fin 2)).law (F := 0) measurable_const
  have : Nonempty (T.Alphabet (Row q r × Fin 2)) := a.nonempty
  refine first_step X.root hs _ a fun S => ?_
  change Everywhere (Sensor.pair _ (mix _ (row P (stack h U)) _)) _
  rw [row_stack]
  exact enter_outer X.wide hν ht.top hj h hp S a

variable [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z] [Nonempty Z]
    {V : Word F n → Law Z}

set_option synthInstance.maxSize 512 in
theorem switch_outer (hν : IsFreeBoundaryState betaChi ν) (ht : Ready X T)
    (hj : X.wide.depth + X.top.W.start ≤ j)
    (hs : Shows X.root.δ (grouped P M) K (Draw.grid T ν 0 (combine M l) r m))
    (h : combine (tri j) n = M) (hp : Masks (row P U) (row P V) X.top.need) :
    Masks (Carrier.Tier.pair (grouped P M) K (stack h U))
      (Carrier.Tier.pair (grouped P M) K (stack h V)) ε := by
  let a := (T.partition (Row q r × Fin 2)).law (F := 0) measurable_const
  refine switch X.root hs _ _ fun S => ?_
  change Everywhere (Sensor.pair _ (mix (row P (stack h U)) (row P (stack h V)) _)) _
  rw [row_stack,row_stack]
  exact ((same_active _ a).symm.pair (Same.refl _)).everywhere
    (outside X.wide hν ht.top hj h hp Set.univ S a)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Path
end
