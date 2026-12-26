module

public import ONModel3D.StatisticalMechanics.Susceptibility.Annulus.Definition
public import ONModel3D.StatisticalMechanics.Susceptibility.Common
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Radius
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current.Axial

/-! The inverse-radius comparison outside the given box in
response/annulus.md (2), and growth of the prescribed mass 8X_R. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Annulus

open Filter MeasureTheory PhaseDiagram
open PhaseDiagram.Decay (axis)
open PhaseDiagram.Decay.Radial (rad mem_box_iff exists_rad)

variable {N : ℕ+} {β : ℝ} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem exterior (h : Threshold.BoundaryState β ν) (hij : i ≠ j) :
    ∃ A : ℝ, 0 < A ∧ ∀ R : ℕ, 1 ≤ R → ∀ k : Fin 3, ∀ x ∉ box R,
      correlation ν x ≤ A * ((R : ℝ) * correlation ν (Pi.single k (R : ℤ))) / rad x := by
  obtain ⟨A, hA, ha⟩ := Decay.Product.Axis.axis_ratio
  refine ⟨A, hA, fun R hR k x hx => ?_⟩
  have hr := le_of_not_ge (mt mem_box_iff.mpr hx)
  obtain ⟨l, hl⟩ := exists_rad x
  have hc := Decay.Current.two_le_coord h x l
  rw [hl] at hc
  rw [Common.correlation_eq, Decay.Current.two_single h k]
  refine hc.trans ?_
  have hm := ha h hij (Or.inl rfl) R (rad x) hR hr
  rw [Decay.Product.Axis.charge_one_eq h, Decay.Product.Axis.charge_one_eq h] at hm
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 / (N : ℝ))
  exact hm.trans_eq (by ring)

theorem growth (h : Threshold.BoundaryState β ν) :
    Tendsto (fun R : ℕ => 8 * boxSum ν R) atTop atTop ∧
      ∀ᶠ R : ℕ in atTop, Real.log R ≤ 2 * Real.log (8 * boxSum ν R) := by
  let a := 8 * ((N : ℝ) / (12 * Real.exp 2 * β))
  have ha : 0 < a := by have := h.pos; unfold a; positivity
  have hl (R : ℕ) : a * R ≤ 8 * boxSum ν R := by
    rw [show a = 8 * ((N : ℝ) / (12 * Real.exp 2 * β)) from rfl, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.linear R) (by norm_num)
  have ht : Tendsto (fun R : ℕ => (R : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ⟨tendsto_atTop_mono hl (ht.const_mul_atTop ha), ?_⟩
  filter_upwards [eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop (-2 * Real.log a)] with R hR hlog
  have hr : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hm := Real.log_le_log (mul_pos ha hr) (hl R)
  rw [Real.log_mul ha.ne' hr.ne'] at hm
  change -2 * Real.log a ≤ Real.log R at hlog
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Annulus
