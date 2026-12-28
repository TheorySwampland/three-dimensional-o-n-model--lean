module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Row
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The moving and stationary trajectories along a common control.
Different weights may use different spaces for the tables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path

open Filter Set

structure Flow (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (T : ℝ → Type*)
    [∀ r, NormedAddCommGroup (T r)] [∀ r, NormedSpace ℝ (T r)] where
  v : ℝ → E
  velocity : ℝ → E
  drift : Row E E
  table : ∀ r, Row E (T r)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ → Type*} [∀ r, NormedAddCommGroup (T r)] [∀ r, NormedSpace ℝ (T r)]

namespace Flow

def discrepancy (P : Flow E T) : ℝ :=
  sSup (P.drift.gap P.v '' Icc (0 : ℝ) 1)

/-- The polynomial defect is local in the column variable. The two
reference errors are given in integral form, with distinct coefficients.
The field producing the table loses one weight gap. -/
structure Bounds (P : Flow E T) (k : ℕ) (C w d L ρ : ℝ) : Prop where
  curve : Curve P.v P.velocity L
  along : P.drift.Along P.v P.velocity
  rows : ∀ r ∈ Ioc (0 : ℝ) 1, (P.table r).Along P.v P.velocity
  bounded : ∃ B : ℝ, ∀ r ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    ‖(P.table r).actual (P.v t)‖ + ‖(P.table r).reference t‖ ≤ B
  zero : P.drift.reference 0 = 0
  reference : ∀ t ∈ Icc (0 : ℝ) 1, ‖P.drift.reference t‖ ≤ C * d
  meet : ∀ r ∈ Ioc (0 : ℝ) 1,
    (P.table r).gap P.v 0 + ‖P.drift.actual (P.v 0)‖ ≤ C * (‖P.v 0‖ ^ (k+1) + w ^ 2)
  residue : ∀ r ∈ Ioc (0 : ℝ) 1, (∫ t in (0 : ℝ)..1, ‖(P.table r).error t‖) ≤ C * d
  small : (∫ t in (0 : ℝ)..1, ‖P.drift.error t‖) ≤ ρ * d
  defect : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    (P.table r).defect P.v t + P.drift.defect P.v t ≤
      C * (‖P.drift.actual (P.v t)‖ + ‖P.v t‖ ^ k + w ^ 2)
  loss : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Ioo 0 r, ∀ t ∈ Icc (0 : ℝ) 1,
    ‖(P.table r).field t - (P.table r).fixed t‖ ≤ C / (r - s) * (P.table s).gap P.v t
  last : ∀ t ∈ Icc (0 : ℝ) 1,
    ‖P.drift.field t - P.drift.fixed t‖ ≤ C * (P.table 1).gap P.v t

variable {P : Flow E T} {k : ℕ} {C w d L ρ : ℝ}

theorem Bounds.lub (h : P.Bounds k C w d L ρ) :
    IsLUB (P.drift.gap P.v '' Icc (0 : ℝ) 1) P.discrepancy :=
  isLUB_csSup ((nonempty_Icc.mpr zero_le_one).image _)
    (isCompact_Icc.image_of_continuousOn (h.along.continuous h.curve)).bddAbove

theorem Bounds.nonneg (h : P.Bounds k C w d L ρ) : 0 ≤ P.discrepancy :=
  (show 0 ≤ P.drift.gap P.v 0 from norm_nonneg _).trans
    (h.lub.1 ⟨0, left_mem_Icc.mpr zero_le_one, rfl⟩)

theorem Bounds.drift_bound (h : P.Bounds k C w d L ρ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖P.drift.actual (P.v t)‖ ≤ P.discrepancy + C * d :=
  (norm_le_norm_sub_add _ (P.drift.reference t)).trans
    (add_le_add (h.lub.1 ⟨t, ht, rfl⟩) (h.reference t ht))

theorem Bounds.defect_bound (h : P.Bounds k C w d L ρ) (hC : 0 ≤ C)
    {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (P.table r).defect P.v t + P.drift.defect P.v t ≤
      C * (P.discrepancy + C * d + L ^ k + w ^ 2) :=
  (h.defect r hr t ht).trans (mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add (h.drift_bound ht) (pow_le_pow_left₀ (norm_nonneg _) (h.curve.bound ht) k))
    le_rfl) hC)

/-- Integrating the local polynomial defects along the common
control incurs one factor of the path length. -/
theorem Bounds.integrated_defect [CompleteSpace E] (h : P.Bounds k C w d L ρ) (hC : 0 ≤ C)
    {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1)
    (hi : IntervalIntegrable (fun t => (P.table r).defect P.v t + P.drift.defect P.v t)
      MeasureTheory.volume 0 1) :
    (∫ t in (0 : ℝ)..1, ((P.table r).defect P.v t + P.drift.defect P.v t) * ‖P.velocity t‖) ≤
      C * (P.discrepancy + C * d + L ^ k + w ^ 2) * L := by
  have ht := intervalIntegral.integral_mono_on zero_le_one hi intervalIntegrable_const
    (fun _ ht => h.defect_bound hC hr ht)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at ht
  have hv : MeasureTheory.AEStronglyMeasurable (fun t => ‖P.velocity t‖)
      (MeasureTheory.volume.restrict (Ioc 0 1)) := by
    apply (aestronglyMeasurable_deriv P.v _).norm.congr
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
    exact congrArg norm (h.curve.deriv t (Ioc_subset_Icc_self ht)).deriv
  have hp (t : ℝ) : 0 ≤ (P.table r).defect P.v t + P.drift.defect P.v t :=
    add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :=
    mul_le_mul_of_nonneg_left (h.curve.speed t ht) (hp t)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht h.curve.nonneg)
  rw [← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_mono_on zero_le_one _ (hi.mul_const L) hm
  refine (hi.mul_const L).mono_fun ?_ ?_
  · rw [uIoc_of_le zero_le_one]
    exact hi.1.aestronglyMeasurable.mul hv
  · rw [uIoc_of_le zero_le_one]
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hp t) (norm_nonneg _))]
    exact (hm t (Ioc_subset_Icc_self ht)).trans (le_abs_self _)

end Flow
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path
end
