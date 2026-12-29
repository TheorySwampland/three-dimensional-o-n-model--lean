module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.BlendChange

/-! The coefficient product and every fixed mask commute with substitution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open MvPowerSeries Reference.Action Reference.Action.Series

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : ι → MvPowerSeries ι ℝ}

omit [Fintype ι] in
theorem blend_embed (x : Series ι (regular hk)) (f : regular hk) :
    blend x (Series.embed f) = linear (multiply f) x := by
  apply Series.ext
  intro d
  rw [blend,operate,lift_embed,term_linear]
  exact times_comm _ _

theorem change_blend (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0)
    (hab : ∀ i, subst a (b i) = X i) (hba : ∀ i, subst b (a i) = X i)
    (x y : Series ι (regular hk)) :
    change b (blend x y) = blend (change b x) (change b y) := by
  refine change_lift ha hb hab hba
    (fun d => multiply (Series.term d x)) (fun d => multiply (Series.term d (change b x))) ?_ y
  intro f
  change change b (blend x (Series.embed f)) = blend (change b x) (Series.embed f)
  rw [blend_embed,change_linear,blend_embed]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
