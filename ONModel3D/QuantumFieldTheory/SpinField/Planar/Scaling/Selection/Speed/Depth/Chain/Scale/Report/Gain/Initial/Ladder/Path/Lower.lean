module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Path.View

/-! Join the two trails. The small cube holds the first
tag report until the lower trail ends. All channels are fixed before
the fine sensor or its width is chosen. -/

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
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] [Nonempty B]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {S : Plan Z (volume : Measure (Heights q))}
    {U : Series F (T.Alphabet (Row q r × Fin 2)) (span 1 N)} {V : Series F A 1}
    {K : Word F (span (span 1 N) j) → Law B}
    {C : ∀ l, Sensor F 0 l → Prop}

open Carrier.Tier (Trail)

structure Bridge (X : Layout ν ε q r m) (S : Plan Z (volume : Measure (Heights q)))
    (T : Plan H (volume : Measure (Heights q))) (N j : ℕ)
    (K : Word F (span (span 1 N) j) → Law B)
    (U : Series F (T.Alphabet (Row q r × Fin 2)) (span 1 N))
    (V : Series F A 1) (P : Sensor F 0 l) : Prop where
  top : Shows X.root.δ (grouped P (span (span 1 N) j)) K
    (Draw.grid S ν 0 (combine (span (span 1 N) j) l) r m)
  tests : Tests ν q r m X.D.test.τ P U j
  view : ∃ Q W, View X T P Q N (U.read 0) V W

def Uniform (C : ∀ l, Sensor F 0 l → Prop) (K : Word F M → Law B) (ε : ℝ) : Prop :=
  ∃ (Z : Type) (_ : Fintype Z) (_ : Nonempty Z) (_ : MeasurableSpace Z)
    (_ : MeasurableSingletonClass Z) (H : Word F M → Law Z) (w : Trail Z),
    ∀ l (P : Sensor F 0 l), C l P → w.Start (grouped P M) K H ε

set_option synthInstance.maxSize 1024 in
theorem assemble (hν : IsFreeBoundaryState betaChi ν) (hs : Ready X S) (ht : Ready X T)
    (hn : X.narrow.depth + X.middle.W.start ≤ N)
    (hj : X.wide.depth + X.top.W.start ≤ j)
    (hc : ∀ l (P : Sensor F 0 l), C l P → Bridge X S T N j K U V P) :
    Uniform C K ε := by
  have : Nonempty (T.Alphabet (Row q r × Fin 2)) :=
    ((T.partition _).law (F := 0) measurable_const).nonempty
  let n := span 1 N
  let M := span n j
  let e := enclose n j 0 (Nat.zero_le _)
  let J := U.read 0
  let D (i : ℕ) := Word (T.Alphabet (Row q r × Fin 2) × Word A (tri (N-i))) (tri j)
  let G (i : ℕ) (hi : i ≤ N) : Word F M → Law (D i) := stack e (pair J (V.tier N i hi))
  have hu : Finish (Origin C M) K ε (U.tier j 0 (Nat.zero_le _)) := by
    refine upper hν hs.grid fun l P hP => ?_
    obtain ⟨a,b,Q,W,d⟩ := hc l P hP
    exact ⟨d.size,a,b⟩
  have hf : Finish (Origin C M) K ε (G N le_rfl) := by
    refine ((forget J (V.tier N N le_rfl)).stack e).finish ?_ hu
    rintro L Z ⟨l,P,hP,h,rfl⟩
    subst L
    obtain ⟨a,_,Q,W,d⟩ := hc l P hP
    exact switch_outer hν hs hj a e (d.last ht)
  have hb : Finish (Origin C M) K ε (G 0 (Nat.zero_le _)) := by
    refine walk (Z := D) G (fun i hi => ((V.next i hi).keep J).stack e) ?_ hf
    rintro i hi L Z ⟨l,P,hP,h,rfl⟩
    subst L
    obtain ⟨a,_,Q,W,d⟩ := hc l P hP
    exact switch_outer hν hs hj a e (d.switch hν ht i hi)
  have hp : ∀ L (Z : Sensor (Word F M) 0 L), Origin C M L Z →
      Masks Z (Carrier.Tier.pair Z K (G 0 (Nat.zero_le _))) ε := by
    rintro L Z ⟨l,P,hP,h,rfl⟩
    subst L
    obtain ⟨a,_,Q,W,d⟩ := hc l P hP
    exact first_outer hν hs hj a e (d.first hν ht hn)
  obtain ⟨w,hw⟩ := hb.start hp
  exact ⟨D 0,_,_,_,_,G 0 (Nat.zero_le _),w,fun l P hP => hw _ _ (origin hP _)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Path
end
