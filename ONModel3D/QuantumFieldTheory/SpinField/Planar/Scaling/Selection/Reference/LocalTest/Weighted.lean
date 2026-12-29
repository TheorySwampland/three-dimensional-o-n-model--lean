module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Peripheral

/-! The finite posterior is the actual reverse block matrix with a normalized formal change of weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open Action MvPowerSeries

variable {ι : Type*} [DecidableEq ι] {e : Estimates hk} (w : Density ι e)
    (S : Finset Site)

/-- The true Radon–Nikodym denominator on the observed letters in S. -/
def Density.image : Density ι e where
  entry d := finite_step e S (w.entry d)
  initial := by rw [w.initial,finite_one]

/-- The finite posterior with input weight w, viewed on the full coarse
observation space. The inverse is the inverse of a unit formal weight. -/
def Density.posterior : MvPowerSeries ι (Module.End ℝ (regular hk)) :=
  invOfUnit (w.image S).operator 1 * (C (finite_step e S) * w.operator)

section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

omit [Fintype A] [Nonempty A] [MeasurableSingletonClass A] [DecidableEq ι] in
theorem posterior_identity (U W : MvPowerSeries ι (Module.End ℝ E))
    (L : Module.End ℝ E) (hu : constantCoeff U = 1) :
    U * (invOfUnit U 1 * (C L * W)) = C L * W := by
  rw [← mul_assoc,mul_invOfUnit _ 1 hu,one_mul]

end

variable [Fintype ι]

theorem Density.normal (x : Action.Series ι (regular hk)) :
    operate (w.image S).operator (operate (w.posterior S) x) =
      Series.linear (finite_step e S) (operate w.operator x) := by
  have he : (w.image S).operator * w.posterior S = C (finite_step e S) * w.operator :=
    posterior_identity _ _ _ (w.image S).operator_zero
  rw [← operate_mul,he,operate_mul,operate_C]

omit [Fintype ι] [DecidableEq ι] in
theorem Density.initial_read : constantCoeff (w.posterior S) = finite_step e S := by
  have h := congrArg constantCoeff
    (posterior_identity (w.image S).operator w.operator (finite_step e S) (w.image S).operator_zero)
  change constantCoeff ((w.image S).operator * w.posterior S) = _ at h
  rwa [map_mul,map_mul,constantCoeff_C,operator_zero,operator_zero,one_mul,mul_one] at h

omit [Fintype ι] [DecidableEq ι] in
theorem stage_letter (f : regular hk) (y : ↥S → A) :
    (source hk).average S y (finite_step e S f).val = Reverse.average K q S (source hk) y f.val := by
  change (source hk).average S y (Reverse.stage (source hk) K q S f.val) = _
  rw [Reverse.stage,Reverse.box_apply,(source hk).average_expand (show S ⊆ S from le_rfl)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
