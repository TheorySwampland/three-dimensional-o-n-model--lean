module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Multiplier.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Multiplier.Packet
import Mathlib.Tactic.Linarith

/-! For the scalar weight the sign is reversed. Covering the desired
real parts from above gives the required lower bound on the derivative
of the conjugate weight. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip

open Set MeasureTheory Complex Polynomial
open scoped Real

variable {R G : ℝ → ℝ} {a b ε : ℝ}

theorem Matched.weight (h : Matched a b R G) (he : 0 < ε) :
    ∃ p q k : ℝ[X], Represents k q ∧
      (∀ u ∈ Icc (-1 : ℝ) 1, p.eval u - R u ∈ Icc 0 (3 * ε)) ∧
      (∀ r ∈ Icc (0 : ℝ) 1, arcTrace a b p r - height r * k.eval r - G r ∈ Icc 0 (6 * ε)) ∧
      cost R G - a ≤ -(π / 4 * q.coeff 1) := by
  obtain ⟨p, k, hp, hk⟩ := h.trace he
  obtain ⟨q, hq⟩ := represents k
  have hl (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 1) : p.eval u - R u ∈ Icc 0 (3 * ε) :=
    ⟨he.le.trans (hp u hu).1.le, (hp u hu).2.le⟩
  refine ⟨p, q, k, hq, hl, fun r hr => by rw [sub_right_comm]; exact hk r hr, ?_⟩
  have hi : IntegrableOn (fun r => height r * k.eval r) (Ioo 0 1) :=
    (continuous_height.mul k.continuous).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have ht : IntegrableOn G (Ioo 0 1) :=
    (h.arc.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have ha : IntegrableOn (arcTrace a b p) (Ioo 0 1) :=
    (arc_continuous a b p).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have ht' := integral_mono_ae hi (ha.sub ht)
    ((ae_restrict_mem measurableSet_Ioo).mono fun r hr => sub_nonneg.mp (hk r (Ioo_subset_Icc_self hr)).1)
  rw [hq.integral, integral_sub' ha ht, arc_mean] at ht'
  have hR : IntegrableOn (fun u => baseWeight u * R u) (Ioo (-1) 1) :=
    ((baseWeight_continuous.continuousOn.mul h.diameter).integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hP : IntegrableOn (fun u => baseWeight u * p.eval u) (Ioo (-1) 1) :=
    (baseWeight_continuous.mul p.continuous).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hb := integral_mono_ae hR hP (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu' : |u| < 1 := abs_lt.mpr hu
    have hw : 0 ≤ baseWeight u := by
      rw [baseWeight, ← sq_abs]
      exact div_nonneg (sub_nonneg.mpr (pow_le_one₀ (abs_nonneg _) hu'.le)) (by norm_num)
    exact mul_le_mul_of_nonneg_left (sub_nonneg.mp (hl u (Ioo_subset_Icc_self hu)).1) hw)
  unfold cost
  linarith only [ht', hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip
