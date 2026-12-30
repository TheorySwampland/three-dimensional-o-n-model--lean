module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Path.Proxy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Path.Independent
import Mathlib.Tactic.Linarith

/-! Use the tags for the upper series and the first
coordinate of the letters for the lower series. A product comparison
is required only on the first cube of the upper series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Path

open MeasureTheory StatisticalMechanics NonGaussian
open Recovery.Letter (Sensor Word)
open Recovery.Letter.Piece (Heights Row)
open Recovery.Letter.Quantize (Plan)
open Recovery.Layer.Band.Tree (combine grouped)
open UniqueCFT.Report (Law)
open Ladder.Cross (Layout Ready)
open Degrade (span)
open Lookup.Single (Near)
open scoped Classical

variable {A F H B Z : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [Fintype F] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
    [Fintype H] [MeasurableSpace H] [MeasurableSingletonClass H]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    [Fintype B]
    {l N j q r : ℕ} {m ε a d : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {T : Plan H (volume : Measure (Heights q))} {X : Layout ν ε q r m}
    {S : Plan Z (volume : Measure (Heights q))}
    {P : Sensor (A × F) 0 l} {Q : Sensor A 0 l} {R : Sensor F 0 l}
    {K : Word (A × F) (span (span 1 N) j) → Law B}

set_option synthInstance.maxSize 1024 in
theorem physical (U : Series F (T.Alphabet (Row q r × Fin 2)) (span 1 N))
    (W : Series A A 1) (hν : IsFreeBoundaryState betaChi ν)
    (hs : Ready X S) (ht : Ready X T) (hl : X.D.test.N ≤ l)
    (hq : Survey.Quiet (X.root.δ/2) (grouped P (span (span 1 N) j)) K)
    (hy : Alike (X.root.δ/2) (row P K) (Draw.grid S ν 0 (combine (span (span 1 N) j) l) r m))
    (ha : Alike a P (Draw.grid S ν 0 l r m)) (ha' : (box 1).card * a ≤ X.bottom.δ)
    (hd : Near d P (Q.pair R)) (hd' : (box (span 1 N)).card * d ≤ X.upper.δ/4)
    (hw : Tests ν q r m X.D.test.τ Q W N)
    (hu : ∀ k ≤ j, Near (min (X.D.test.τ/2) (X.upper.δ/2))
      (row P (project (U.read k) Prod.snd)) (Draw.grid T ν 0 (combine (span (span 1 N) k) l) r m)) :
    Bridge X S T N j K (U.projected Prod.snd) (W.projected Prod.fst) P := by
  let J : Word F (span 1 N) → Law (T.Alphabet (Row q r × Fin 2)) := U.read 0
  have hJ : Near (X.upper.δ/2) (row P (project J Prod.snd)) (Draw.grid T ν 0 (combine (span 1 N) l) r m) :=
    Near.mono (hu 0 (Nat.zero_le _)) (min_le_right _ _)
  refine ⟨Alike.shows hy X.root.positive.le hq,fun k hk =>
    nearby ht (Near.mono (hu k hk) (min_le_left _ _)),Q,W,hl,hw,
    ha.base ha' hν hs hl (hw 0 (Nat.zero_le _)),
    Near.mono hJ (half_le_self X.upper.positive.le),?_⟩
  intro i hi
  exact Near.mono (local_pair J (W.tier N i hi) hd hJ) (by linarith only [hd'])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Path
end
