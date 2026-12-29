module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.InsertLaw

/-! Pass the recovered posterior from embedded tests to arbitrary formal inputs. -/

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

theorem Predicts.lift_recover (h : Predicts w cubes.box T) (k : Predicts w (puncture i) U)
    (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0)
    (hab : ∀ i, subst a (b i) = X i) (hba : ∀ i, subst b (a i) = X i)
    {u : Density ι e} (hl : LetterLaw b u i U) (z : Series ι (regular hk)) :
    lift (u.gamma i) (backward b T z) = backward b U z := by
  let P : (ι →₀ ℕ) → Module.End ℝ (regular hk) := fun d =>
    ∑ c ∈ cutoff d, coeff d (c.prod fun i j => a i ^ j) • (u.gamma i) c
  have hs : ∀ f, change a (lift (u.gamma i) (Series.embed f)) = lift P (Series.embed f) := by
    intro f
    apply Series.ext
    intro d
    simp only [change,AddMonoidHom.coe_mk,ZeroHom.coe_mk,term_ofFn,lift_embed,
      P,LinearMap.sum_apply,LinearMap.smul_apply]
  have ht : (lift P).comp (lift T) = lift U := by
    apply Series.lift_ext
    intro f
    have he := congrArg (change a) (h.recover k ha hb hab hba hl f)
    change change a (lift (u.gamma i) (change b (lift T (Series.embed f)))) =
      change a (change b (lift U (Series.embed f))) at he
    rw [change_lift hb ha hba hab _ _ hs,change_undo ha hb hab,change_undo ha hb hab] at he
    exact he
  refine (change_undo hb ha hba _).symm.trans ?_
  change change b (change a (lift (u.gamma i) (change b (lift T z)))) = change b (lift U z)
  rw [change_lift hb ha hba hab _ _ hs,change_undo ha hb hab]
  exact congrArg (change b) (DFunLike.congr_fun ht z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
