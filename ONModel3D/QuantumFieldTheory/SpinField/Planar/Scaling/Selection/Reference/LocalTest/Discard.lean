module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Letter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Mass

/-! Omitting the only output block that can see a fine letter erases the tilted fine deletion for every finite posterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open Reference.Action Reference.Action.Series MvPowerSeries
open scoped RealInnerProductSpace

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {e : Estimates hk}
    {S U : Finset Site} {w : Density ι e}

theorem weighted_omit (hc : Mixing.Interior K) (i : Site)
    (hS : S ⊆ U) (hi : parent K i ∉ U) (x : ↥S → A)
    (z : Series ι (regular hk)) (d : ι →₀ ℕ) :
    (w.image U).report S x (operate (w.posterior U) (lift (w.gamma i) z)) d =
      (w.image U).report S x (operate (w.posterior U) z) d := by
  have he := (normalized_same w.operator_zero (eliminate e i) _ _).mp (w.repeated i z)
  replace he := congrArg (Series.term d) he
  rw [term_linear,term_linear] at he
  rw [w.weighted_report hS,w.weighted_report hS]
  have ht : parent K i ∉ S := fun hh => hi (hS hh)
  let f := Series.term d (w.reading (lift (w.gamma i) z))
  let g := Series.term d (w.reading z)
  have hs : eliminate e (parent K i) (reverse e f) = eliminate e (parent K i) (reverse e g) := by
    rw [← eliminate_parent e hc i f, ← eliminate_parent e hc i g]
    exact congrArg (fun u => eliminate e (parent K i) (reverse e u)) he
  exact (condition_inner ht x _).symm.trans ((congrArg
    (fun v : regular hk => ⟪(Hilbert.tests q).word S x,v.val⟫) hs).trans (condition_inner ht x _))

theorem posterior_omit (hc : Mixing.Interior K) (i : Site)
    (hi : parent K i ∉ U) (z : Series ι (regular hk)) :
    operate (w.posterior U) (lift (w.gamma i) z) = operate (w.posterior U) z := by
  apply cancel_unit _ (w.image U).operator_zero
  rw [w.normal,w.normal]
  apply Series.ext
  intro d
  let f := Series.term d (w.reading (lift (w.gamma i) z))
  let g := Series.term d (w.reading z)
  have ht : finite_step e U f = finite_step e U g := by
    apply Subtype.ext
    change Reverse.stage (source hk) K q U f.val = Reverse.stage (source hk) K q U g.val
    rw [Reverse.stage,Reverse.box_apply,Reverse.box_apply]
    apply congrArg ((Hilbert.tests q).expand U)
    funext y
    rw [← stage_letter (e := e) U f y,← stage_letter (e := e) U g y]
    apply mul_left_cancel₀ ((source hk).positive U y).ne'
    rw [← inner_average hk,← inner_average hk,stage_inner e le_rfl,stage_inner e le_rfl]
    have hr := weighted_omit (w := w) hc i (show U ⊆ U from le_rfl) hi y z d
    rw [w.weighted_report le_rfl,w.weighted_report le_rfl] at hr
    exact hr
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
