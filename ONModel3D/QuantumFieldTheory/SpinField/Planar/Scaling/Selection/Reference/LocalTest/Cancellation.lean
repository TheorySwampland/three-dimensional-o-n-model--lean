module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Peripheral

/-! Exterior factors cancel without dividing pointwise by a test with only finite moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open Action Action.Series MvPowerSeries

variable {ι : Type*} [DecidableEq ι] {e : Estimates hk}
    {w u h : Density ι e}

/-- Weighted columns before division by any local denominator. -/
def Density.reading (u : Density ι e) (z : Series ι (regular hk)) := operate u.operator z

def Density.excludes (u : Density ι e) (i : Site) : Prop :=
  ∀ d, eliminate e i (u.entry d) = u.entry d

theorem Density.through {i : Site} (hu : u.excludes i)
    (z y : Series ι (regular hk)) (he : linear (eliminate e i) z = linear (eliminate e i) y) :
    linear (eliminate e i) (u.reading z) = linear (eliminate e i) (u.reading y) := by
  apply Series.ext
  intro d
  rw [term_linear,term_linear,reading,reading,operate,lift_term,lift_term,map_sum,map_sum]
  refine sum_congr rfl fun a _ => ?_
  have hv := congrArg (Series.term a.2) he
  rw [term_linear,term_linear] at hv
  exact times_through e i (hu a.1) _ _ hv

variable [Fintype ι]

theorem Density.discard {i : Site} (hu : u.excludes i)
    (hw : w.operator = u.operator * h.operator) (z : Series ι (regular hk)) :
    linear (eliminate e i) (w.reading (lift (h.gamma i) z)) =
      linear (eliminate e i) (w.reading z) := by
  rw [reading,reading,hw,operate_mul,operate_mul]
  apply Density.through hu
  exact (normalized_same h.operator_zero (eliminate e i) _ _).mp (h.repeated i z)

theorem Density.canonical {i : Site} (hu : u.excludes i)
    (hw : w.operator = u.operator * h.operator) (z : Series ι (regular hk)) :
    lift (w.gamma i) z = lift (h.gamma i) z := by
  have he := Density.discard hu hw z
  change operate (normalized (eliminate e i) w.operator) z = _
  let P := eliminate e i
  have ht : linear P (lift (h.gamma i) z) = lift (h.gamma i) z := by
    change linear P (operate (normalized P h.operator) z) = operate (normalized P h.operator) z
    rw [← operate_C,← operate_mul,normalized_range h.operator_zero (eliminate_square e i)]
  exact ((normalized_same w.operator_zero P z _).mpr he.symm).trans
    (normalized_fixed w.operator_zero (eliminate_square e i) _ ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
