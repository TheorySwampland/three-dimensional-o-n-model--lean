module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Recovered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.FineOmit

/-! True box limits satisfy the two posterior reading laws after single-letter identification of the output density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open MvPowerSeries Reference.Action Reference.Action.Series
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {B : Channel (width m) A}
    {hB : B.push q = q} {e : Estimates hB}
    {h : Action.Series ι (regular hB)} {h0 : Series.term 0 h = 0}
    {T : (ι →₀ ℕ) → Module.End ℝ (regular hB)} {a b : ι → MvPowerSeries ι ℝ}

theorem Predicts.agreement (ht : Predicts (weight_box e h h0) cubes.box T)
    (hc : Mixing.Interior B) (hh : Homogeneous q)
    (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0)
    (hab : ∀ i, subst a (b i) = X i) (hba : ∀ i, subst b (a i) = X i)
    (hl : ∀ i : Site, ∃ U, Predicts (weight_box e h h0) (puncture i) U ∧ LetterLaw b (weight_root e h h0 hh i) i U) :
    Agreement b T (weight_root e h h0 hh) := by
  let u := weight_root e h h0 hh
  constructor
  · intro i S hi x f d
    let j := parent B i
    obtain ⟨U,k,hr⟩ := hl j
    have he : lift ((u j).gamma j) (backward b T
        (lift ((weight_root e h h0 hh i).gamma i) (Series.embed f))) =
        lift ((u j).gamma j) (backward b T (Series.embed f)) := by
      rw [ht.lift_recover k ha hb hab hba hr,ht.lift_recover k ha hb hab hba hr]
      exact congrArg (change b) (k.omit_root hc hh f)
    exact ((u j).report_eq j _ _).mp he S hi x d
  intro i S hi y x f d
  obtain ⟨U,k,hr⟩ := hl i
  refine ((u i).report_eq i _ _).mp ?_ S hi y d
  exact (ht.insert_letter k ha hb hab hba hr x f).trans
    (ht.recover k ha hb hab hba hr _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
