module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Path.Cast

/-! Three tests in a common enclosing frame. Adjacent scales
use the mixed menu, a terminal step keeps only the common report,
and a sufficiently large enclosing frame adds an optional report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Path

open MeasureTheory StatisticalMechanics NonGaussian
open Recovery.Letter (Sensor)
open Recovery.Letter.Piece (Heights Row)
open Recovery.Letter.Quantize (Plan)
open Recovery.Layer.Band.Tree (combine combine_assoc grouped)
open Carrier.Tier (mix Masks)
open UniqueCFT.Report (Law)
open Ladder.Cross (Design Menu Outer)
open Sheet (Projects)
open scoped Classical

variable {A B H : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] [Nonempty B]
    [Fintype H] [MeasurableSpace H] [MeasurableSingletonClass H]
    {M l n g j q r : ℕ} {m ε : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {T : Plan H (volume : Measure (Heights q))} {D : Design ν ε q r m}
    {P : Sensor A 0 (combine n l)}

set_option synthInstance.maxSize 512 in
theorem adjacent {Q : Sensor B 0 (combine (combine 1 n) l)}
    (hν : IsFreeBoundaryState betaChi ν) (ht : Menu D T) (hl : D.test.N ≤ l)
    (hp : Projects ν q r m D.test.τ P) (hq : Projects ν q r m D.test.τ Q)
    (hg : g = combine (tri j) 1)
    (h : combine g n = M) (h' : combine (tri j) (combine 1 n) = M) (S : Set Site) :
    Everywhere ((Draw.grid T ν 0 (combine M l) r m).pair
      (mix (grouping h P) (grouping h' Q) S)) ε := by
  subst g
  let X := castWidth Q (combine_assoc 1 n l)
  have hx : Projects ν q r m D.test.τ X := cast_projects hq _
  have he := (congrArg (combine (tri j)) (combine_assoc 1 n l).symm).trans (toWidth h' l)
  let a := (T.partition (Row q r × Fin 2)).law (F := 0) measurable_const
  have hm := ht.adjacent (L := combine n l) hν (hl.trans ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _)))
    hp hx j Set.univ S a (Or.inr rfl)
  have ha := ((same_active _ a).symm.pair (Same.refl _)).everywhere hm
  have hb := ha.cast (e := he)
  rw [cast_pair,cast_grid,cast_mix] at hb
  have hy : Same (castWidth (grouped X (tri j)) he) (grouping h' Q) :=
    fun _ => Matching.refl _
  exact ((Same.refl _).pair ((grouping_step h he P).choice hy S)).everywhere hb

set_option synthInstance.maxSize 512 in
theorem terminal [Nonempty (T.Alphabet (Row q r × Fin 2))] (ht : Menu D T) (hl : D.test.N ≤ l)
    (hp : Projects ν q r m D.test.τ P) (h : combine 0 n = n) (S : Set Site) :
    let Y := Draw.grid T ν 0 (combine n l) r m
    Everywhere (mix (Y.pair (grouping h P)) Y S) ε := by
  intro Y
  let a := P.read (Stress.Fixed.exterior 0) 0
  have hh := ht.first (L := combine n l) (hl.trans (Nat.le_add_left _ _)) hp S a
  have h₁ := (leave P Y a S).everywhere hh
  exact (((Same.refl Y).pair (same_unit h P).symm).choice (Same.refl Y) S).everywhere h₁

set_option synthInstance.maxSize 512 in
theorem outside {Q : Sensor B 0 (combine n l)} {R : Outer ε} (F : R.Fits ν q r m)
    (hν : IsFreeBoundaryState betaChi ν) (hT : Split.Frozen T ν r m R.t.δ)
    (hj : F.depth + R.W.start ≤ j) (h : combine (tri j) n = M)
    (hp : Masks P Q R.need) (U S : Set Site) (a : Law (T.Alphabet (Row q r × Fin 2))) :
    Everywhere ((masked (Draw.grid T ν 0 (combine M l) r m) a U).pair
      (mix (grouping h P) (grouping h Q) S)) ε := by
  have hv := F.pair hν hT hj (X := mix P Q (children (tri j) S))
    (hp (children (tri j) S)) U a
  have hb := hv.cast (e := toWidth h l)
  rw [cast_pair,cast_mask,cast_grid] at hb
  exact ((Same.refl _).pair (group_choice h P Q S)).everywhere hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Path
end
