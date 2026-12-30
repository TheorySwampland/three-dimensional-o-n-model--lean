module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Path.Series

/-! The upper part of the trail. Every adjacent pair is tested
at the corresponding two projection widths. The last step discards
the final auxiliary observation in the common cube. -/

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
open Ladder.Cross (Design Menu Layout)
open Sheet (Projects)
open Degrade (span)
open scoped Classical

variable {A F H B : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [Fintype F] [Fintype H] [MeasurableSpace H] [MeasurableSingletonClass H]
    {l n N q r : ℕ} {m ε : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {T : Plan H (volume : Measure (Heights q))} {D : Design ν ε q r m}
    {P : Sensor F 0 l} {U : Series F A n}

def Tests (ν : ProbabilityMeasure (SpinConfiguration 2)) (q r : ℕ) (m δ : ℝ)
    (P : Sensor F 0 l) (U : Series F A n) (N : ℕ) : Prop :=
  ∀ i ≤ N, Projects ν q r m δ (row P (U.read i))

set_option synthInstance.maxSize 512 in
theorem Tests.adjacent (h : Tests ν q r m D.test.τ P U N)
    (hν : IsFreeBoundaryState betaChi ν) (ht : Menu D T) (hl : D.test.N ≤ l)
    (i : ℕ) (hi : i < N) (S : Set Site) :
    Everywhere ((Draw.grid T ν 0 (combine (span n N) l) r m).pair
      (mix (row P (U.tier N i hi.le)) (row P (U.tier N (i+1) hi)) S)) ε := by
  rw [Series.read_tier,Series.read_tier]
  exact Path.adjacent hν ht hl (h i hi.le) (h (i+1) hi)
    (between N i hi) (enclose n N i hi.le) (enclose n N (i+1) hi) S

set_option synthInstance.maxSize 512 in
theorem Tests.terminal [Nonempty (T.Alphabet (Row q r × Fin 2))]
    (h : Tests ν q r m D.test.τ P U N) (ht : Menu D T) (hl : D.test.N ≤ l) (S : Set Site) :
    let Y := Draw.grid T ν 0 (combine (span n N) l) r m
    Everywhere (mix (Y.pair (row P (U.tier N N le_rfl))) Y S) ε := by
  intro Y
  have ha : D.test.N ≤ combine (span n N) l := hl.trans (Nat.le_add_left _ _)
  let Q := row P (U.read N)
  let a := Q.read (Stress.Fixed.exterior 0) 0
  have hm := ht.first ha (h N le_rfl) S a
  refine (((Same.refl Y).pair (U.same_end P N).symm).choice (Same.refl Y) S).everywhere ?_
  exact (leave Q Y a S).everywhere hm

variable [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] [Nonempty B]
    {C : ∀ l, Sensor F 0 l → Prop} {K : Word F (span n N) → Law B}
    {X : Layout ν ε q r m}

set_option synthInstance.maxSize 512 in
theorem upper (hν : IsFreeBoundaryState betaChi ν) (ht : Menu X.D T)
    (hc : ∀ l (P : Sensor F 0 l), C l P → X.D.test.N ≤ l ∧
      Shows X.root.δ (grouped P (span n N)) K (Draw.grid T ν 0 (combine (span n N) l) r m) ∧
      Tests ν q r m X.D.test.τ P U N) :
    Finish (Origin C (span n N)) K ε (U.tier N 0 (Nat.zero_le _)) := by
  have : Nonempty (T.Alphabet (Row q r × Fin 2)) :=
    ((T.partition _).law (F := 0) measurable_const).nonempty
  refine walk (Z := fun i => Word A (tri (N-i))) (U.tier N)
    (fun i hi => U.next i hi) ?_ (last ?_)
  · rintro i hi L W ⟨l,P,hP,e,rfl⟩
    subst L
    obtain ⟨hl,hs,hg⟩ := hc l P hP
    exact switch X.root hs _ _ fun S => (hg.adjacent hν ht hl i hi S).mono X.top_le
  · rintro L W ⟨l,P,hP,e,rfl⟩
    subst L
    obtain ⟨hl,hs,hg⟩ := hc l P hP
    exact final_step X.root hs _ fun S => (hg.terminal ht hl S).mono X.top_le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Path
end
