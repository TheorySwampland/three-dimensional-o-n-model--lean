module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Differential.Unit
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Differential.Slice
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Integration of a one-sided coordinate derivative on a box. The derivative
can be unbounded below, so we establish its integrability before using Fubini. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Differential

open MeasureTheory Function Set Slope

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ι → ℝ}
local notation "E" => (ι → ℝ)
local notation "U" => Icc (0 : ℝ) 1

variable {F G : (ι → ℝ) → ℝ} {i : ι} {M : ℝ}

omit [Fintype ι] in
private theorem line_derivative (hd : 0 < d i) (hM : 0 ≤ M) (x : E)
    (h : ∀ a ∈ Icc 0 (d i), ∀ b ∈ Icc 0 (d i), a ≤ b →
      F (update x i b) - F (update x i a) ≤ M * (b - a))
    (h01 : F (update x i 0) ≤ F (update x i (d i)))
    (hf : ∀ᵐ t ∂volume.restrict U, HasDerivAt (fun r => F (update (line d x i t) i r))
      (G (line d x i t)) (line d x i t i)) :
    IntegrableOn (fun t => G (line d x i t)) U ∧
      0 ≤ (∫ t in U, G (line d x i t)) ∧ (∫ t in U, ‖G (line d x i t)‖) ≤ 2 * M := by
  have ht {t : ℝ} (ht : t ∈ U) : d i * t ∈ Icc 0 (d i) :=
    ⟨mul_nonneg hd.le ht.1, mul_le_of_le_one_right hd.le ht.2⟩
  refine integral_flux (F := fun t => F (line d x i t) / d i) hM ?_ ?_ ?_
  · intro a ha b hb hab
    rw [← sub_div, div_le_iff₀ hd]
    refine (h _ (ht ha) _ (ht hb) (by gcongr)).trans_eq ?_
    ring
  · simpa only [line, mul_zero, mul_one] using div_le_div_of_nonneg_right h01 hd.le
  · filter_upwards [hf] with t ht
    simp only [line, update_idem, update_self] at ht
    have h1 := (ht.comp t ((hasDerivAt_id' t).const_mul (d i))).div_const (d i)
    exact h1.congr_deriv (by unfold line; field_simp)

theorem box_derivative (hd : ∀ j, 0 < d j) (hM : 0 ≤ M)
    (hg : AEStronglyMeasurable G (volume.restrict (Icc 0 d)))
    (h : ∀ x ∈ Icc 0 d, ∀ a ∈ Icc 0 (d i), ∀ b ∈ Icc 0 (d i), a ≤ b →
      F (update x i b) - F (update x i a) ≤ M * (b - a))
    (h01 : ∀ x ∈ Icc 0 d, F (update x i 0) ≤ F (update x i (d i)))
    (hf : ∀ᵐ x ∂volume.restrict (Icc 0 d),
      HasDerivAt (fun r => F (update x i r)) (G x) (x i)) :
    IntegrableOn G (Icc 0 d) ∧ 0 ≤ ∫ x in Icc 0 d, G x := by
  have hb : ∀ᵐ x ∂volume.restrict (Icc 0 d), IntegrableOn (fun t => G (line d x i t)) U ∧
      0 ≤ (∫ t in U, G (line d x i t)) ∧ (∫ t in U, ‖G (line d x i t)‖) ≤ 2 * M := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_line hd i hf] with x hx hx'
    exact line_derivative (hd i) hM x (h x hx) (h01 x hx) hx'
  have : IsFiniteMeasure (volume.restrict (Icc 0 d)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  have hp := preserving_line hd i
  have hm := hg.comp_measurePreserving hp
  have hi : IntegrableOn G (Icc 0 d) := by
    refine (hp.integrable_comp hg).mp ((integrable_prod_iff hm).mpr
      ⟨hb.mono fun _ hx => hx.1, ?_⟩)
    refine (integrable_const (2 * M)).mono' hm.norm.integral_prod_right' ?_
    filter_upwards [hb] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hx.2.2
  refine ⟨hi, ?_⟩
  rw [integral_line hd i hi]
  exact integral_nonneg_of_ae (hb.mono fun _ hx => hx.2.1)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Differential
end
