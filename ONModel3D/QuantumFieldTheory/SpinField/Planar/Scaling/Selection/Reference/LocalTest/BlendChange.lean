module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Blend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Compatibility

/-! Conjugate formal test operators using the true inverse coordinate substitutions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open MvPowerSeries Reference.Action Reference.Action.Series

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup E] [Module ℝ E]
    {a b : ι → MvPowerSeries ι ℝ}

theorem change_linear (a : ι → MvPowerSeries ι ℝ) (u : Module.End ℝ E) (x : Series ι E) :
    change a (linear u x) = linear u (change a x) := by
  apply Series.ext
  intro d
  simp only [term_linear,change,AddMonoidHom.coe_mk,ZeroHom.coe_mk,term_ofFn,map_sum,map_smul]

omit [DecidableEq ι] in
theorem change_undo (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0)
    (hab : ∀ i, subst a (b i) = X i) (x : Series ι E) : change a (change b x) = x := by
  apply detected
  intro L
  rw [evaluate_change ha,evaluate_change hb,undo ha hb hab]

theorem change_lift (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0)
    (hab : ∀ i, subst a (b i) = X i) (hba : ∀ i, subst b (a i) = X i)
    (P Q : (ι →₀ ℕ) → Module.End ℝ E)
    (he : ∀ f, change b (lift P (Series.embed f)) = lift Q (Series.embed f)) (x : Series ι E) :
    change b (lift P x) = lift Q (change b x) := by
  let V : Series ι E →ₗ[MvPowerSeries ι ℝ] Series ι E := {
    toFun := fun z => change b (lift P (change a z))
    map_add' := fun z y => by simp only [map_add]
    map_smul' := fun p z => by
      rw [change_smul ha,map_smul,change_smul hb,undo hb ha hba,RingHom.id_apply] }
  have hu : V = lift Q := by
    apply Series.lift_ext
    intro f
    change change b (lift P (change a (Series.embed f))) = _
    rw [change_embed ha,he]
  have ht := DFunLike.congr_fun hu (change b x)
  change change b (lift P (change a (change b x))) = _ at ht
  rwa [change_undo ha hb hab] at ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
