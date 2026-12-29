module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.BackwardMask

/-! Given the root equation on letter tests, the reciprocal correction has normalized reading one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open MvPowerSeries Reference.Action Reference.Action.Series

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {e : Estimates hk} {w : ℕ → Density ι e}
    {T U : (ι →₀ ℕ) → Module.End ℝ (regular hk)} {i : Site}
    {a b : ι → MvPowerSeries ι ℝ}

/-- Reading the corresponding unit tests at the root. -/
def LetterLaw (b : ι → MvPowerSeries ι ℝ) (u : Density ι e) (i : Site)
    (U : (ι →₀ ℕ) → Module.End ℝ (regular hk)) : Prop :=
  ∀ x : ↥({i} : Finset Site) → A, lift (u.gamma i)
    (linear (flag {i} x) (Series.embed ⟨_,regular_one e⟩)) =
      backward b U (Series.embed ((label (hk := hk)).pull K {i} x ⟨_,regular_one e⟩))

theorem Predicts.corrected (h : Predicts w cubes.box T) (k : Predicts w (puncture i) U)
    (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0)
    (hab : ∀ i, subst a (b i) = X i) (hba : ∀ i, subst b (a i) = X i)
    {u : Density ι e} (hl : LetterLaw b u i U) (x : ↥({i} : Finset Site) → A) :
    lift (u.gamma i) (linear (flag {i} x) (backward b T (Series.embed (undoLetter e i x)))) =
      Series.embed ⟨_,regular_one e⟩ := by
  let f : regular hk := ⟨_,regular_one e⟩
  let p := (label (hk := hk)).pull K {i} x f
  have he := h.masked k ha hb hab hba x f
  rw [h.constant hb] at he
  have hp : eliminate e i (U 0 p) = U 0 p := k.outside p 0
  have hu := congrArg (Series.term 0) he
  have hzero (v z : Series ι (regular hk)) :
      Series.term 0 (blend v z) = times (Series.term 0 v) (Series.term 0 z) := by
    rw [blend,operate,lift_initial]
    rfl
  rw [term_linear,Series.initial,hzero,term_linear,backward_initial hb,
    backward_initial hb,Series.initial,Series.initial,h.approaches.start,
    multiply_cut,times_comm] at hu
  have hn : Series.term 0 (backward b U (Series.embed p)) = U 0 p := by
    rw [backward_initial hb,Series.initial]
  refine blend_cancel e (p := backward b U (Series.embed p))
    (by rw [hn]; exact letter_inverse e i x hp hu.symm) ?_
  rw [blend_unit _ e,← u.blend_outer _ _ (k.exterior b p)]
  exact (congrArg (lift (u.gamma i)) he.symm).trans (hl x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
