module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Boltzmann
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.MarkedLimit

/-! Products of prediction and letter tables, and the module identity for normalized conditional expectation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open MvPowerSeries Reference.Action Reference.Action.Series

variable {ι : Type*} [DecidableEq ι] {e : Estimates hk}
    (x y : Series ι (regular hk))

def blend (x y : Series ι (regular hk)) :=
  operate (generator (fun d => Series.term d x)) y

theorem blend_term (d : ι →₀ ℕ) :
    Series.term d (blend x y) =
      ∑ a ∈ antidiagonal d, times (Series.term a.1 x) (Series.term a.2 y) := by
  rw [blend,operate,lift_term]
  rfl

theorem blend_comm : blend x y = blend y x := by
  apply Series.ext
  intro d
  rw [blend_term,blend_term,Finsupp.sum_antidiagonal_swap d
    (fun i j => times (Series.term i y) (Series.term j x))]
  exact sum_congr rfl fun a _ => times_comm _ _

theorem blend_unit (e : Estimates hk) : blend x (Series.embed ⟨_,regular_one e⟩) = x := by
  apply Series.ext
  intro d
  rw [blend,operate,lift_embed]
  exact times_unit e _

theorem blend_through (S : Finset Site) (y₀ : ↥S → A) :
    blend x (linear (flag S y₀) y) = linear (flag S y₀) (blend x y) := by
  apply Series.ext
  intro d
  simp only [blend_term,term_linear,map_sum]
  exact sum_congr rfl fun a _ => multiply_cut _ _ _ _

variable [Fintype ι]

theorem blend_assoc : ∀ z : Series ι (regular hk), blend (blend x y) z = blend x (blend y z) := by
  let V := generator fun d => Series.term d x
  let W := generator fun d => Series.term d y
  have he : generator (fun d => Series.term d (blend x y)) = V * W := by
    apply MvPowerSeries.ext
    intro d
    rw [coeff_mul]
    apply LinearMap.ext
    intro f
    rw [LinearMap.sum_apply]
    change times (Series.term d (blend x y)) f = _
    rw [blend_term,times_comm]
    change multiply f _ = _
    rw [map_sum]
    exact sum_congr rfl fun a _ =>
      (times_comm f _).trans (times_assoc _ _ _)
  intro z
  unfold blend at *
  rw [he]
  exact operate_mul V W z

variable (w : Density ι e) {i : Site}

theorem Density.blend_outer (hy : linear (eliminate e i) y = y) :
    lift (w.gamma i) (blend y x) = blend y (lift (w.gamma i) x) := by
  let T := generator (fun d => Series.term d y)
  have ht : Commute (C (eliminate e i)) T := by
    apply MvPowerSeries.ext
    intro d
    rw [coeff_C_mul,coeff_mul_C]
    apply LinearMap.ext
    intro g
    have he := congrArg (Series.term d) hy
    rw [term_linear] at he
    change eliminate e i (times (Series.term d y) g) = times (Series.term d y) (eliminate e i g)
    rw [← eliminate_outer e i he g,fixed_times e i _ he _ (eliminate_idem _ _ _)]
  have hw : Commute w.operator T := generator_commute _ _
  have hc := normalized_commute w.operator_zero ht hw
  change operate (normalized (eliminate e i) w.operator) (operate T x) =
    operate T (operate (normalized (eliminate e i) w.operator) x)
  rw [← operate_mul,hc.eq,operate_mul]

theorem Density.output_fixed (i : Site) :
    linear (eliminate e i) (lift (w.gamma i) x) = lift (w.gamma i) x := by
  change linear (eliminate e i) (operate (normalized (eliminate e i) w.operator) x) =
    operate (normalized (eliminate e i) w.operator) x
  rw [← operate_C,← operate_mul,normalized_range w.operator_zero (eliminate_square e i)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
