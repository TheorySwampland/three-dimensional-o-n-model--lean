module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.WeightMotion

/-! Conditional normalization commutes with centered coordinate changes on actual weighted data. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open MvPowerSeries Reference.Action Reference.Action.Series

variable {ι : Type} [Fintype ι] [DecidableEq ι] {e : Estimates hk}
    {a b : ι → MvPowerSeries ι ℝ} {w v : Density ι e}

omit [Fintype ι] in
theorem Density.read_blend (u : Density ι e) (x : Series ι (regular hk)) :
    u.reading x = blend (u.reading (Series.embed ⟨_,regular_one e⟩)) x := by
  apply Series.ext
  intro d
  rw [blend_term,reading,operate,lift_term]
  refine sum_congr rfl fun c _ => ?_
  rw [reading,operate,lift_embed]
  change times (u.entry c.1) _ = times (times (u.entry c.1) ⟨_,regular_one e⟩) _
  rw [times_unit e]

theorem Density.change_read (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0)
    (hab : ∀ i, subst a (b i) = X i) (hba : ∀ i, subst b (a i) = X i)
    (hv : change b (v.reading (Series.embed ⟨_,regular_one e⟩)) =
      w.reading (Series.embed ⟨_,regular_one e⟩)) (x : Series ι (regular hk)) :
    change b (v.reading x) = w.reading (change b x) := by
  rw [v.read_blend x,change_blend ha hb hab hba,hv,← w.read_blend]

theorem Density.change_gamma (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0)
    (hab : ∀ i, subst a (b i) = X i) (hba : ∀ i, subst b (a i) = X i)
    (hv : change b (v.reading (Series.embed ⟨_,regular_one e⟩)) =
      w.reading (Series.embed ⟨_,regular_one e⟩)) (i : Site) (x : Series ι (regular hk)) :
    change b (lift (v.gamma i) x) = lift (w.gamma i) (change b x) := by
  change change b (lift (v.gamma i) x) = operate (normalized (eliminate e i) w.operator) (change b x)
  rw [← normalized_fixed w.operator_zero (eliminate_square e i) (change b (lift (v.gamma i) x))
    (by rw [← change_linear,v.output_fixed]),normalized_same w.operator_zero]
  have he := (normalized_same v.operator_zero (eliminate e i) _ _).mp (v.repeated i x)
  replace he := congrArg (change b) he
  rw [change_linear,change_linear] at he
  have hs := Density.change_read ha hb hab hba hv
  unfold Density.reading at hs
  simp only [hs] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
