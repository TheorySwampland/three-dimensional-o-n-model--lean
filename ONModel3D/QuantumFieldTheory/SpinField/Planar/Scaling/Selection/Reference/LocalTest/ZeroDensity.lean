module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.RootAgreement

/-! Identify the undeformed finite posterior and every positive-order zero term without normalized limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open MvPowerSeries Reference.Action Reference.Action.Series

variable {ι : Type*} [DecidableEq ι] (e : Estimates hk)

theorem flat_entry {w : Density ι e} (hw : w.operator = 1) (d : ι →₀ ℕ) :
    w.entry d = if d = 0 then ⟨_,regular_one e⟩ else 0 := by
  rw [← w.coefficient_one,hw,coeff_one]
  split <;> rfl

theorem flat_posterior (S : Finset Site) {w : Density ι e} (hw : w.operator = 1) :
    w.posterior S = C (finite_step e S) := by
  have he : (w.image S).operator = 1 := by
    apply MvPowerSeries.ext
    intro d
    ext f : 1
    change times (finite_step e S (w.entry d)) f = _
    rw [flat_entry e hw,coeff_one]
    split
    · rw [finite_one]
      exact DFunLike.congr_fun (multiply_one e) _
    rw [map_zero,times_comm]
    exact map_zero (multiply f)
  have hh := posterior_identity (w.image S).operator w.operator (finite_step e S)
    (w.image S).operator_zero
  change (w.image S).operator * w.posterior S = _ at hh
  rwa [he,hw,one_mul,mul_one] at hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
