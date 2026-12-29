module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Approach

/-! The true weighted prediction preserves the constant column in every order, also after an omitted reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open Reference.Action Reference.Action.Series MvPowerSeries

variable {ι : Type*} {e : Estimates hk} {w : ℕ → Density ι e}
    {J : ℕ → Finset Site} {T : (ι →₀ ℕ) → Module.End ℝ (regular hk)}

theorem Density.initial_apply (v : Density ι e) (S : Finset Site) :
    coeff 0 (v.posterior S) = finite_step e S :=
  (coeff_zero_eq_constantCoeff_apply _).trans (v.initial_read S)

theorem Density.coefficient_one (v : Density ι e) (d : ι →₀ ℕ) :
    coeff d v.operator ⟨_,regular_one e⟩ = v.entry d :=
  (times_comm (v.entry d) _).trans (DFunLike.congr_fun (multiply_one e) _)

variable [Fintype ι] [DecidableEq ι]

omit [Fintype A] [MeasurableSingletonClass A] [Nonempty A] in
theorem cancel_unit {E : Type*} [AddCommGroup E] [Module ℝ E]
    (U : MvPowerSeries ι (Module.End ℝ E)) (hu : constantCoeff U = 1)
    {x y : Action.Series ι E} (h : operate U x = operate U y) : x = y := by
  have hh := congrArg (operate (invOfUnit U 1)) h
  rwa [← operate_mul,← operate_mul,invOfUnit_mul _ 1 hu,operate_one,operate_one] at hh

theorem Density.constant_test (v : Density ι e) (S : Finset Site) :
    let f : regular hk := ⟨_,regular_one e⟩
    operate (v.posterior S) (Series.embed f) = Series.embed f := by
  intro f
  have hu : operate (v.image S).operator (Series.embed f) =
      operate (v.image S).operator (operate (v.posterior S) (Series.embed f)) := by
    rw [v.normal]
    apply Series.ext
    intro d
    rw [term_linear,operate,operate,lift_embed,lift_embed]
    exact ((v.image S).coefficient_one d).trans (congrArg (finite_step e S) (v.coefficient_one d).symm)
  exact (cancel_unit _ (v.image S).operator_zero hu).symm

theorem Approaches.fixed (ht : Approaches w J T) (d : ι →₀ ℕ) :
    T d ⟨_,regular_one e⟩ = if d = 0 then ⟨_,regular_one e⟩ else 0 := by
  let f : regular hk := ⟨_,regular_one e⟩
  refine Subtype.ext (tendsto_nhds_unique (ht d f) ?_)
  refine tendsto_const_nhds.congr fun n => ?_
  have he := congrArg (Series.term d) ((w n).constant_test (J n))
  rw [operate,lift_embed,term_embed] at he
  exact congrArg Subtype.val he.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
