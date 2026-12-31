module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Surface.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Weight
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The exponential secant extends smoothly at zero. On a
bounded set of logarithmic directions a single scaling factor
places the whole corresponding segment in the positive cone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Surface

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open Optics (intensity window)
open Expansion (affine)
open scoped Topology

def ratio (d s b : ℝ) := -d*b * dslope exp 0 (s*(-d*b))

def delta (d : ℝ) (L D : Point 2 → ℝ) (s : ℝ) (y : Point 2) :=
  intensity d L y * ratio d s (D y)

theorem ratio_zero (d b : ℝ) : ratio d 0 b = -d*b := by
  simp [ratio,dslope_same]

theorem ratio_exp (d s b : ℝ) : 1 + s * ratio d s b = exp (s*(-d*b)) := by
  have hh := sub_smul_dslope exp 0 (s*(-d*b))
  rw [sub_zero,smul_eq_mul,exp_zero] at hh
  rw [ratio,← mul_assoc,hh,add_sub_cancel]

theorem secant (d : ℝ) (L D : Point 2 → ℝ) (s : ℝ) :
    affine (intensity d L) (delta d L D s) s = intensity d (L+s • D) := by
  funext y
  simp only [affine,delta,intensity,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [show -d * (L y + s*D y) = -d*L y + s*(-d*D y) by ring,exp_add,← ratio_exp]
  ring

theorem window_affine (i : ℕ) (p q : Point 2 → ℝ) (s : ℝ) :
    window (affine p q s) i = affine (window p i) (window q i) s := by
  funext y
  simp only [affine,window,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem ratio_smooth (d : ℝ) : ContDiff ℝ 1 (fun p : ℝ × ℝ => ratio d p.1 p.2) := by
  have hs : ContDiff ℝ 1 (dslope exp 0) :=
    contDiff_iff_contDiffAt.mpr fun x => (analyticAt_rexp.dslope 0).contDiffAt
  unfold ratio
  fun_prop

theorem ratio_bound (d R : ℝ) :
    ∃ κ > (0:ℝ), ∀ {s b : ℝ}, |s| ≤ 1 → |b| ≤ R → |2*κ*ratio d s b| ≤ 1 := by
  obtain ⟨M,hM⟩ := ((isCompact_Icc (a := (-1:ℝ)) (b := 1)).prod
    (isCompact_Icc (a := -R) (b := R))).exists_bound_of_continuousOn
      (ratio_smooth d).continuous.continuousOn
  refine ⟨1/(2*(1+|M|)),by positivity,fun {s b} hs hb => ?_⟩
  have he := (hM (s,b) ⟨abs_le.mp hs,abs_le.mp hb⟩).trans (le_abs_self _)
  rw [Real.norm_eq_abs] at he
  rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2 * (1/(2*(1+|M|))))]
  refine (mul_le_mul_of_nonneg_left (he.trans (le_add_of_nonneg_left one_pos.le))
    (by positivity : (0:ℝ) ≤ 2 * (1/(2*(1+|M|))))).trans_eq ?_
  field_simp

theorem segment_mem {s d t κ : ℝ} {L D : Point 2 → ℝ} {y : Point 2}
    (hd : |2*κ*ratio d s (D y)| ≤ 1) (ht : |t| ≤ 1) :
    affine (intensity d L) ((2*κ) • delta d L D s) t y ∈ Icc 0 (2*intensity d L y) := by
  have hp : 0 < intensity d L y := exp_pos _
  have he := abs_le.mp (show |t * (2*κ*ratio d s (D y))| ≤ 1 by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans hd)
  have hh := mul_le_mul_of_nonneg_left he.1 hp.le
  have hj := mul_le_mul_of_nonneg_left he.2 hp.le
  simp only [affine,delta,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mem_Icc]
  constructor <;> linarith only [hh,hj]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Surface
end
