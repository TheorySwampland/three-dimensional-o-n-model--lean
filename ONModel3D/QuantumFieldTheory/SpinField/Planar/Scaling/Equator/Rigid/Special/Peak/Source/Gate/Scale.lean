module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Gate.Germ
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Gate.Clip
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The normalized position is controlled by the physical distance
to the first mark divided by the size of the source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Gate

open Real Motion
open QFTInfra.Foundation (Point radius)
open scoped ContDiff

def width (s : ℝ) := min 1 (√s)⁻¹

def scale (t s u : ℝ) (x : Point 2) := exp t * width s * U s x u

def origin (s u : ℝ) (x : Point 2) := -(u/width s) • x

theorem width_pos {s : ℝ} (hs : 0 < s) : 0 < width s := by unfold width; positivity

theorem smaller (t : ℝ) {s u : ℝ} (hs : 0 < s) (hu : 0 ≤ u) (x y : Point 2) :
    ‖ratio t s u x • y‖ / depth (mark s u x) ≤ ‖y‖ / (scale t s u x * depth (origin s u x)) := by
  have hr := sqrt_pos.mpr hs
  have hw := width_pos hs
  have hU := U_pos hs.le x u
  have hB : 0 < scale t s u x := by unfold scale; positivity
  rw [norm_smul,Real.norm_of_nonneg (ratio_pos t hs _ _).le,
    div_le_div_iff₀ (depth_pos _) (mul_pos hB (depth_pos _))]
  have he : √s * width s ≤ 1 := by
    rw [mul_comm,← le_div_iff₀ hr,one_div]
    exact min_le_right ..
  unfold scale depth origin mark ratio
  rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right he (norm_nonneg y)]

def radial (s ε t u A : ℝ) (x y : Point 2) : Data :=
  (fixed s u x A,parameters (mark s u x) 0 (amplitude t s ε u x y))

theorem radial_eq (s ε t u A : ℝ) (x : Point 2) {y z : Point 2} (h : radius y = radius z) :
    radial s ε t u A x y = radial s ε t u A x z := by
  unfold radial amplitude
  rw [h]

theorem data {s ε A u : ℝ} {x : Point 2} (t : ℝ) (hs : 0 < s) (hε : 0 < ε)
    (hu : 0 ≤ u) (ha : 0 < A) (hx : A ≤ ‖x‖/100) (hr : √s*u*A ≤ 1) (y : Point 2) :
    ‖physical s ε t u A x y‖ ≤ 100 ∧ ‖radial s ε t u A x y‖ ≤ 100 ∧
    dist (physical s ε t u A x y) (radial s ε t u A x y) ≤
      24 * (‖y‖ / (scale t s u x * depth (origin s u x))) := by
  have hf := (fixed_norm hs.le hu ha hx hr).trans (show (16:ℝ) ≤ 100 by norm_num)
  have hK := amplitude_nonneg t hs hε u x y
  have hp (z) := (norm_parameters (mark s u x) z hK).trans (show (4:ℝ) ≤ 100 by norm_num)
  unfold physical radial
  refine ⟨max_le hf (hp _),max_le hf (hp _),?_⟩
  rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg]
  exact (parameters_dist _ _ hK).trans (mul_le_mul_of_nonneg_left (smaller t hs hu x y) (by norm_num))

theorem regular {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) (t u A : ℝ) (x y : Point 2) :
    ContDiff ℝ ∞ (fun v => movingGate s ε (lengthLog t s (x+A • v) u) y) := by
  apply contDiff_iff_contDiffAt.mpr
  intro w
  let d := physical s ε t u A (x+A • w) y
  have h : ContDiff ℝ ∞ (fun v : Point 2 => (d,v-w)) :=
    contDiff_const.prodMk (contDiff_id.sub contDiff_const)
  refine (smooth.comp h).contDiffAt.congr_of_eventuallyEq ?_
  have he : Filter.Tendsto (fun v => v-w) (nhds w) (nhds 0) :=
    by
      have ht : ContinuousAt (fun v : Point 2 => v-w) w := by fun_prop
      simpa only [sub_self] using ht.tendsto
  filter_upwards [he.eventually (germ hs hε t u A (x+A • w) y)] with v hv
  change _ = model d (v-w)
  change model d (v-w) = movingGate s ε (lengthLog t s (x+A • w + A • (v-w)) u) y at hv
  rw [hv,smul_sub,add_assoc,add_comm (A • w),sub_add_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Gate
end
