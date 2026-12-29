module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.RootSubstitution

/-! Read the single-letter equation in forward coordinates, then transport it to the density of the invariant reading. -/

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
    {hB : B.push q = q} {e : Estimates hB} {hh : Homogeneous q}
    {a b : ι → MvPowerSeries ι ℝ} {h : Series ι (regular hB)} {h0 : Series.term 0 h = 0}
    {U : (ι →₀ ℕ) → Module.End ℝ (regular hB)}

/-- The single-site test after the forward update. -/
def RootEquation (v : Density ι e) (i : Site) (U : (ι →₀ ℕ) → Module.End ℝ (regular hB)) : Prop :=
  ∀ x : ↥({i} : Finset Site) → A,
    lift (v.gamma i) (linear (flag {i} x) (Series.embed ⟨_,regular_one e⟩)) =
      lift U (Series.embed ((label (hk := hB)).pull B {i} x ⟨_,regular_one e⟩))

theorem RootEquation.letter (ha : ∀ i, constantCoeff (a i) = 0)
    (hb : ∀ i, constantCoeff (b i) = 0) (hab : ∀ i, subst a (b i) = X i)
    (hba : ∀ i, subst b (a i) = X i) {g0 : Series.term 0 (change a h) = 0}
    {i : Site} (he : RootEquation (weight_root e (change a h) g0 hh i) i U) :
    LetterLaw b (weight_root e h h0 hh i) i U := by
  intro x
  have hu := congrArg (change b) (he x)
  rw [linear_embed,root_substitution e hh ha hb hab hba h h0 g0,← linear_embed] at hu
  exact hu

theorem Predicts.with_roots {T : (ι →₀ ℕ) → Module.End ℝ (regular hB)}
    (ht : Predicts (weight_box e h h0) cubes.box T)
    (hc : Mixing.Interior B) (ha : ∀ i, constantCoeff (a i) = 0)
    (hb : ∀ i, constantCoeff (b i) = 0) (hab : ∀ i, subst a (b i) = X i)
    (hba : ∀ i, subst b (a i) = X i) {g0 : Series.term 0 (change a h) = 0}
    (hr : ∀ i, ∃ U, Predicts (weight_box e h h0) (puncture i) U ∧
      RootEquation (weight_root e (change a h) g0 hh i) i U) :
    Agreement b T (weight_root e h h0 hh) := by
  refine ht.agreement hc hh ha hb hab hba fun i => ?_
  obtain ⟨V,k,hl⟩ := hr i
  exact ⟨V,k,RootEquation.letter ha hb hab hba hl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
