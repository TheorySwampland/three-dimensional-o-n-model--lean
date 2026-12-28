module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Fold.Source

/-! The untwisted denominator changes by at most the exponential
of twice the interaction meeting the pinned planes. This cost is paid
once per turn of the folded phase. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Fold

open MeasureTheory StatisticalMechanics PhaseDiagram XY Susceptibility
open FixedCenter.Large.Plane (tablePartition tableWeight charge)
open Imaginary (total total_one)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  (G : NonGaussian.Bridge.Graph V E) (s : V → Option Bool)

abbrev edgeField := Sum.elim (active G s) (field G s)

def base := XY.partition (charge G.left G.right) (edgeField G s) 1

theorem base_pos : 0 < base G s := XY.partition_pos _ _ _

theorem cost_ratio : Real.exp (∑ e, constant G s e) * base G s ≤
    Real.exp (2 * loss G s) * XY.partition G.charge G.coupling 1 := by
  have hi {F : Type} [Fintype F] (q : F → XY.Charge V) (A : F → ℝ) :=
    (XY.continuous_angleWeight q A 1).integrable_of_hasCompactSupport
      (μ := XY.product V) (.of_compactSpace _)
  have hr (x : Circle) : |XY.re x| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe _)
  unfold base XY.partition
  rw [← integral_const_mul,← integral_const_mul]
  refine integral_mono ((hi _ _).const_mul _) ((hi _ _).const_mul _) fun z => ?_
  rw [angleWeight,angleWeight,← Real.exp_add,← Real.exp_add,Real.exp_le_exp,
    Fintype.sum_sum_type]
  simp only [edgeField,charge,Sum.elim_inl,Sum.elim_inr,Pi.one_apply,mul_one]
  have h₁ : (∑ x, field G s x * XY.re (evaluation x z)) ≤ ∑ x, field G s x :=
    Finset.sum_le_sum fun x _ =>
      mul_le_of_le_one_right (field_nonneg _ _ x) (abs_le.mp (hr _)).2
  have h₂ : (∑ e, active G s e * XY.re (G.charge e z)) ≤ loss G s +
      ∑ e, G.coupling e * XY.re (G.charge e z) := by
    rw [loss,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    linarith only [mul_nonneg (sub_nonneg.mpr (active_bounds G s e).2)
      (neg_le_iff_add_nonneg'.mp (abs_le.mp (hr (G.charge e z))).1)]
  change (∑ e, constant G s e) + ((∑ e, active G s e * XY.re (G.charge e z)) +
    ∑ x, field G s x * XY.re (evaluation x z)) ≤ _
  linarith only [h₁,h₂,loss_eq G s]

theorem tilt_pos (φ : V → ℝ) :
    0 < Ray.tilt G.left G.right (active G s) (field G s) (Leg.gradient G.left G.right φ) := by
  refine div_pos ((base_pos G s).trans_le
    (FixedCenter.Large.Plane.partition_le_table _ ?_ _)) (base_pos G s)
  rintro (e|x)
  · exact (active_bounds G s e).1
  · exact field_nonneg G s x

variable {G s} {b : E → ℝ} {φ : V → ℝ}

theorem total_reduced (h : Compatible G s b φ) :
    total (reduced G s) G.coupling b 1 =
      Real.exp (∑ e, constant G s e) * base G s *
        Ray.tilt G.left G.right (active G s) (field G s) (Leg.gradient G.left G.right φ) := by
  rw [total_one,tablePartition]
  simp_rw [weight_eq h]
  rw [integral_const_mul,Complex.re_ofReal_mul,Ray.tilt,mul_assoc]
  exact congrArg (Real.exp (∑ e, constant G s e) * ·) (mul_div_cancel₀ _ (base_pos G s).ne').symm

theorem log_ratio_le (h : Compatible G s b φ) :
    Real.log (total G.charge G.coupling b 1 / XY.partition G.charge G.coupling 1) ≤
      2 * loss G s + Real.log
        (Ray.tilt G.left G.right (active G s) (field G s) (Leg.gradient G.left G.right φ)) := by
  have hp := XY.partition_pos G.charge G.coupling 1
  have ht := tilt_pos G s φ
  have h₁ := (pin_le G s b).trans_eq (total_reduced h)
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right (cost_ratio G s) ht.le)
  rw [mul_right_comm] at h₂
  have h₃ := Real.log_le_log (div_pos (Imaginary.total_pos _ _ _ G.nonneg) hp)
    ((div_le_iff₀ hp).mpr h₂)
  rwa [Real.log_mul (Real.exp_pos _).ne' ht.ne',Real.log_exp] at h₃

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Fold
end
