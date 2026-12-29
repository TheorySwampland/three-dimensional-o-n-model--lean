module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Slit.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Slit.Geometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two parts of the curved slit have separated complements after the end windows are read. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Slit

open Set Metric UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot (D window_D)
open Arm.Opening (ends window_ends disk)
open Arm.Buffer (cap)
open scoped Pointwise

variable (f : Curve) {r a e : ℝ} {z w : ℂ}

def rest (f : Curve) (r a e : ℝ) := keep f r e \ prior f r a e
def lip (f : Curve) (r a e : ℝ) := seam f r e ∩ ends r (a/2)
def core (f : Curve) (r a e : ℝ) := seam f r e \ lip f r a e

theorem window_rest (r a e : ℝ) : Sweep.Window (rest f r a e) :=
  (window_keep f r e).sdiff (window_prior f r a e)

theorem window_lip (r a e : ℝ) : Sweep.Window (lip f r a e) :=
  (window_seam f r e).inter (window_ends r (a/2))

theorem window_core (r a e : ℝ) : Sweep.Window (core f r a e) :=
  (window_seam f r e).sdiff (window_lip f r a e)

theorem cover (r a e : ℝ) : lip f r a e ∪ core f r a e = seam f r e := by
  rw [union_comm]
  exact sdiff_union_of_subset inter_subset_left

theorem retain (r a e : ℝ) : rest f r a e ∪ prior f r a e = keep f r e :=
  sdiff_union_of_subset inter_subset_left

theorem keep_seam (r e : ℝ) : keep f r e ∪ seam f r e = D r := by
  rw [union_comm]
  exact sdiff_union_of_subset inter_subset_left

theorem complete_cover (r a e : ℝ) : seam f r e ∪ rest f r a e ∪ prior f r a e = D r := by
  rw [union_assoc,retain,union_comm,keep_seam]

private theorem seam_re (hr : 0 < r) (hz : z ∈ seam f r e) :
    |z.re| ≤ e*r + (r-|z.im|)/4 := by
  have hz' : |z.re-f.line r z.im| < e*r :=
    lt_of_not_ge fun h => hz.2 ⟨hz.1,h⟩
  have him := (Complex.abs_im_le_norm z).trans_lt (disk.mp hz.1)
  have hline := f.line_end hr z.im
  rw [abs_of_nonpos (sub_nonpos.mpr him.le),neg_sub] at hline
  linarith only [abs_sub_abs_le_abs_sub z.re (f.line r z.im),hline,hz'.le]

theorem inner_lip (hr : 0 < r) (ha : 0 < a) (ha' : a ≤ 1/8) (he : e ≤ a/8)
    (hz : z ∈ lip f r a e) (hw : w ∉ prior f r a e ∪ (seam f r e ∪ cap r (1/2))) :
    a/8*r ≤ ‖z-w‖ := by
  by_contra! hd
  have hae := mul_le_mul_of_nonneg_right he hr.le
  have has := mul_le_mul_of_nonneg_right ha' hr.le
  have hx := abs_lt.mp ((Complex.abs_re_le_norm (z-w)).trans_lt hd)
  have hy := abs_lt.mp ((Complex.abs_im_le_norm (z-w)).trans_lt hd)
  rw [Complex.sub_re] at hx
  rw [Complex.sub_im] at hy
  have hzim := abs_lt.mp ((Complex.abs_im_le_norm z).trans_lt (disk.mp hz.1.1))
  have hEnd : r-a/2*r < |z.im| := hz.2.2
  have hre := seam_re f hr hz.1
  have hs : w ∈ strip (2*r) (-((1/2)*r)) ((1/2)*r) := by
    rw [mem_strip,abs_lt]
    exact ⟨⟨by linarith only [hzim.1,hy.2,has,hr],by linarith only [hzim.2,hy.1,has,hr]⟩,
      by linarith only [hre,hEnd,hx.2,hae,has,hr,neg_le_abs z.re],
      by linarith only [hre,hEnd,hx.1,hae,has,hr,le_abs_self z.re]⟩
  have hD : w ∈ D r := by
    by_contra h
    exact hw (Or.inr (Or.inr ⟨hs,h⟩))
  have hK : w ∈ keep f r e := by
    by_contra h
    exact hw (Or.inr (Or.inl ⟨hD,h⟩))
  refine hw (Or.inl ⟨hK,hD,?_⟩)
  change r-a*r < |w.im|
  have har := mul_pos ha hr
  rcases lt_abs.mp hEnd with h | h
  · linarith only [h,hy.1,hy.2,le_abs_self w.im,neg_le_abs w.im,har]
  linarith only [h,hy.1,hy.2,le_abs_self w.im,neg_le_abs w.im,har]

theorem inner_core (hr : 0 < r) (ha : 0 < a) (he : e ≤ a/8) (hz : z ∈ core f r a e)
    (hw : w ∉ prior f r a e ∪ (seam f r e ∪ rest f r a e)) : a/8*r ≤ ‖z-w‖ := by
  by_contra! hh
  have hzI : |z.im| ≤ r-a/2*r := not_lt.mp fun h => hz.2 ⟨hz.1,hz.1.1,h⟩
  have hwD : w ∉ D r := by
    rwa [union_comm,complete_cover] at hw
  have h := norm_sub_norm_le w z
  rw [norm_sub_rev] at h
  linarith only [hzI,seam_re f hr hz.1,Complex.norm_le_abs_re_add_abs_im z,
    mul_le_mul_of_nonneg_right he hr.le,mul_pos ha hr,not_lt.mp (mt disk.mpr hwD),h,hh]

theorem keep_scale {N : ℝ} (hN : 0 < N) (hr : 0 < r) (e : ℝ) :
    magnify N (keep f r e) = keep f (N*r) e := by
  ext z
  obtain ⟨w,rfl⟩ := (MulAction.surjective₀ hN.ne' : Function.Surjective (N • · : ℂ → ℂ)) z
  change N • w ∈ N • keep f r e ↔ N • w ∈ keep f (N*r) e
  rw [smul_mem_smul_set_iff₀ hN.ne']
  have hD : N • w ∈ D (N*r) ↔ w ∈ D r := by
    rw [Seam.disk,Seam.disk,← Seam.magnify_ball_zero hN]
    exact smul_mem_smul_set_iff₀ hN.ne' _ _
  have hline : f.line (N*r) (N*w.im) = N*f.line r w.im := by
    have h : (N*w.im)/(N*r) = w.im/r := by field_simp [hN.ne',hr.ne']
    rw [Curve.line,Curve.line,h,mul_assoc]
  simp only [keep,mem_inter_iff,mem_ofPred_eq,hD,Complex.smul_im,Complex.smul_re,smul_eq_mul,
    hline,← mul_sub,abs_mul,abs_of_pos hN,show e*(N*r)=N*(e*r) by ring,
    mul_le_mul_iff_right₀ hN]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Slit
end
