module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.LetterInverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.ChangeProduct
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Mass

/-! Transport the marked posterior identity and its exterior range through the centered coordinate change. -/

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

omit [Fintype ι] in
theorem Predicts.visible (h : Predicts w cubes.box T) (k : Predicts w (puncture i) U)
    (x : ↥({i} : Finset Site) → A) (f : regular hk) :
    linear (flag {i} x) (lift T (Series.embed f)) =
      blend (lift U (Series.embed ((label (hk := hk)).pull K {i} x f)))
        (linear (flag {i} x) (lift T (Series.embed (undoLetter e i x)))) := by
  rw [blend_through,blend_comm]
  apply Series.ext
  intro d
  simp only [term_linear,blend_term,lift_embed]
  exact (h.transfer k x f d).symm

theorem Predicts.exterior (k : Predicts w (puncture i) U)
    (b : ι → MvPowerSeries ι ℝ) (f : regular hk) :
    linear (eliminate e i) (backward b U (Series.embed f)) = backward b U (Series.embed f) := by
  change linear (eliminate e i) (change b (lift U (Series.embed f))) =
    change b (lift U (Series.embed f))
  rw [← change_linear]
  apply congrArg (change b)
  apply Series.ext
  intro d
  rw [term_linear,lift_embed,k.outside]

theorem Predicts.masked (h : Predicts w cubes.box T) (k : Predicts w (puncture i) U)
    (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0)
    (hab : ∀ i, subst a (b i) = X i) (hba : ∀ i, subst b (a i) = X i)
    (x : ↥({i} : Finset Site) → A) (f : regular hk) :
    linear (flag {i} x) (backward b T (Series.embed f)) =
      blend (backward b U (Series.embed ((label (hk := hk)).pull K {i} x f)))
        (linear (flag {i} x) (backward b T (Series.embed (undoLetter e i x)))) := by
  have he := congrArg (change b) (h.visible k x f)
  rw [change_linear,change_blend ha hb hab hba,change_linear] at he
  exact he

theorem Predicts.constant (h : Predicts w cubes.box T)
    (hb : ∀ i, constantCoeff (b i) = 0) :
    backward b T (Series.embed ⟨_,regular_one e⟩) = Series.embed ⟨_,regular_one e⟩ := by
  have hu : lift T (Series.embed ⟨_,regular_one e⟩) = Series.embed ⟨_,regular_one e⟩ := by
    apply Series.ext
    intro d
    rw [lift_embed,term_embed,h.approaches.fixed]
  change change b (lift T _) = _
  rw [hu,change_embed hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
