module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Principal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Row
public import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring

/-! Evaluate a pulled-back reference and a moving Taylor polynomial
on the same control path. This realizes the error in the row equation
as the tangent contraction of the analytic one-form. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue

open Selection.Path Set

variable {ι E T H : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {α : ι →₀ ℕ} {y : ι → ℝ} {i : ι} {r K : ℝ} {N : ℕ}

variable (φ : (ι → ℝ) → E) (Z : (ι → ℝ) → T) (W : (ι → ℝ) → E →L[ℝ] T)

def column (y : ι → ℝ) (i : ι) (t : ℝ) : E := φ (axis y i t) - φ y

def speed (y : ι → ℝ) (i : ι) (t : ℝ) : E := fderiv ℝ φ (axis y i t) (direction y i)

def form (z : ι → ℝ) : (ι → ℝ) →L[ℝ] T :=
  fderiv ℝ Z z - (W z).comp (fderiv ℝ φ z)

def row (Y : E → T) (U : E → E →L[ℝ] T) (y : ι → ℝ) (i : ι) : Row E T where
  actual := Y
  reference := Z ∘ axis y i
  field := U ∘ column φ y i
  fixed := W ∘ axis y i
  error := fun t => form φ Z W (axis y i t) (direction y i)

variable {φ Z W} {h : (ι → ℝ) → H}

theorem curve (hc : ∀ z, ‖z‖ ≤ r → ContDiffAt ℝ 1 φ z)
    (hd : ∀ z, ‖z‖ ≤ r → ‖fderiv ℝ φ z‖ ≤ K) (hy : ‖y‖ ≤ r) (i : ι) :
    Curve (column φ y i) (speed φ y i) (K * |y i|) := by
  refine ⟨by simp [column], ?_, ?_⟩
  · intro t ht
    have hx := (axis_norm y i ht).trans hy
    have hp := (hc _ hx).differentiableAt_one.hasFDerivAt.comp_hasDerivAt t
      (axis_derivative y i t)
    have he := hp.sub (hasDerivAt_const t (φ y))
    rw [sub_zero] at he
    exact he
  intro t ht
  exact (fderiv ℝ φ (axis y i t)).le_of_opNorm_le_of_le
    (hd _ ((axis_norm y i ht).trans hy)) (norm_direction y i).le

theorem along {Y : E → T} (U : E → E →L[ℝ] T)
    (hc : ∀ z, ‖z‖ ≤ r → ContDiffAt ℝ 1 φ z)
    (hz : ∀ z, ‖z‖ ≤ r → ContDiffAt ℝ 1 Z z)
    (hw : ∀ z, ‖z‖ ≤ r → ContinuousAt W z)
    (hy : ‖y‖ ≤ r)
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ Y (column φ y i t)) :
    (row φ Z W Y U y i).Along (column φ y i) (speed φ y i) := by
  have hu (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := (axis_norm y i ht).trans hy
  refine ⟨ha, ?_, ?_⟩
  · intro t ht
    have hp := (hz _ (hu _ ht)).differentiableAt_one.hasFDerivAt.comp_hasDerivAt t
      (axis_derivative y i t)
    simpa only [row, form, speed, Function.comp_apply, sub_apply,
      ContinuousLinearMap.comp_apply, add_sub_cancel] using hp
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  intro t ht
  have he : ContinuousAt (form φ Z W) (axis y i t) :=
    ((hz _ (hu _ ht)).continuousAt_fderiv one_ne_zero).sub
      ((hw _ (hu _ ht)).clm_comp ((hc _ (hu _ ht)).continuousAt_fderiv one_ne_zero))
  exact ((he.comp (axis_derivative y i t).continuousAt).clm_apply
    continuousAt_const).norm.continuousWithinAt

theorem row_error {C : ι → (ι →₀ ℕ) → T} {q : ℕ} (Y : E → T)
    (U : E → E →L[ℝ] T) (hh : Principal h α r K) (hy : ‖y‖ ≤ r)
    (hi : 0 < α i) (hq : q ≤ 1) (hs : Convergent (form φ Z W) C r)
    (ha : ArcOrder α q C) (hc : factor C r α q ≤ K) :
    (∫ t in (0 : ℝ)..1, ‖(row φ Z W Y U y i).error t‖) ≤ K ^ 2 * ‖y‖ ^ q * ‖h y‖ := by
  apply (hs.integral ha hq hy hi).trans
  exact (mul_le_mul (mul_le_mul_of_nonneg_right hc (pow_nonneg (norm_nonneg _) _))
    (hh.lower hy) (abs_nonneg _)
    (mul_nonneg hh.constant (pow_nonneg (norm_nonneg _) _))).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue
end
