module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Squeeze.Definition
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Squeeze.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity


/-! One support box and joint smoothness through the moving projective pole. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson

open MeasureTheory Set Filter
open scoped Topology ContDiff

variable {g : ℝ → ℝ} {a R : ℝ}

theorem squeeze_pos (q : ℝ) (g : ℝ → ℝ) {y : ℝ} (hy : 0 < 1-a*y) :
    squeeze q a g y = (1-a*y)^(q-2) * g (y/(1-a*y)) := by
  simp only [squeeze,hy,↓reduceIte]

private theorem inner (hR : 0 < R) (ha : |a| ≤ (4*R)⁻¹) : |a| < (2*R)⁻¹ :=
  ha.trans_lt (inv_strictAnti₀ (by positivity) (by linarith))

private theorem outside (q : ℝ) (hR : 0 < R) (hs : ∀ z, R ≤ |z| → g z = 0)
    (ha : |a| < (2*R)⁻¹) (y : ℝ) (hy : 2*R ≤ |y|) : squeeze q a g y = 0 := by
  rw [squeeze]
  split
  · rename_i ht
    have hm : R * |a| ≤ 1/2 := by
      rw [← one_div] at ha
      have hu := (lt_div_iff₀ (by positivity : 0 < 2*R)).mp ha
      linarith
    have hr : R ≤ |y/(1-a*y)| := by
      rw [abs_div, abs_of_pos ht, le_div_iff₀ ht]
      have hf := mul_le_mul_of_nonneg_right hm (abs_nonneg y)
      have hh : -(a*y) ≤ |a| * |y| := by rw [← abs_mul]; exact neg_le_abs _
      nlinarith only [hy,hf,mul_le_mul_of_nonneg_left hh hR.le]
    rw [hs _ hr,mul_zero]
  · rfl

theorem squeeze_support (q : ℝ) (hR : 0 < R) (hs : ∀ z, R ≤ |z| → g z = 0)
    (ha : |a| ≤ (4*R)⁻¹) (y : ℝ) (hy : 2*R ≤ |y|) : squeeze q a g y = 0 :=
  outside q hR hs (inner hR ha) y hy

theorem squeeze_compact (q : ℝ) (hR : 0 < R) (hs : ∀ z, R ≤ |z| → g z = 0)
    (ha : |a| ≤ (4*R)⁻¹) : HasCompactSupport (squeeze q a g) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(2*R)) (b := 2*R))
  intro y hy
  rw [mem_Icc,← abs_le]
  exact le_of_not_gt fun h => hy (squeeze_support q hR hs ha y h.le)

theorem squeeze_smooth (q : ℝ) (hR : 0 < R) (hs : ∀ z, R ≤ |z| → g z = 0)
    (hg : ContDiff ℝ ∞ g) (ha : |a| ≤ (4*R)⁻¹) (y : ℝ) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => squeeze q p.1 g p.2) (a,y) := by
  by_cases hy : 2*R < |y|
  · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    have h₁ : ContinuousAt (fun p : ℝ × ℝ => |p.1|) (a,y) := by fun_prop
    have h₂ : ContinuousAt (fun p : ℝ × ℝ => |p.2|) (a,y) := by fun_prop
    filter_upwards [h₁.eventually (gt_mem_nhds (inner hR ha)),
      h₂.eventually (lt_mem_nhds hy)] with p hp hq
    exact outside q hR hs hp _ (le_of_lt hq)
  let F (p : ℝ × ℝ) := 1-p.1*p.2
  have hf : 0 < F (a,y) := by
    refine sub_pos.mpr ((le_abs_self (a*y)).trans_lt ?_)
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (not_lt.mp hy) (abs_nonneg _)).trans_lt
      (by
        have hu := inner hR ha
        rw [← one_div,lt_div_iff₀ (by positivity)] at hu
        exact hu)
  have hd : ContDiffAt ℝ ∞ F (a,y) := by unfold F; fun_prop
  refine ((hd.rpow_const_of_ne (p := q-2) hf.ne').mul
    (hg.contDiffAt.comp _ (contDiffAt_snd.div hd hf.ne'))).congr_of_eventuallyEq ?_
  filter_upwards [hd.continuousAt.eventually (lt_mem_nhds hf)] with p hp
  simp only [squeeze,show 0 < 1-p.1*p.2 from hp,↓reduceIte]
  rfl

theorem squeeze_test (q : ℝ) (hR : 0 < R) (hs : ∀ z, R ≤ |z| → g z = 0)
    (hg : ContDiff ℝ ∞ g) (ha : |a| ≤ (4*R)⁻¹) : ContDiff ℝ ∞ (squeeze q a g) :=
  contDiff_iff_contDiffAt.mpr fun y =>
    (squeeze_smooth q hR hs hg ha y).comp y (contDiffAt_const.prodMk contDiffAt_id)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson
