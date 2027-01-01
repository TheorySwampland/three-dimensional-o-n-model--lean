module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pressure.Field.Speed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Local source cost, independent of the outer cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pressure

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (cov bulk)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (CompactSource PositiveSource Pricing Rate)
open Price (Paid Hole)
open Source.Expansion (Schedule affine Series)
open scoped Classical

variable {F : Frame} {B C D K M H L U X₀ A a u v d q b r l γ t ε : ℝ}
    {f g ω : Point 2 → ℝ} {x y : Point 2} {z : Site} {P : Pricing F.ν B}
    {Y X : Observable} {I : Finset Site}
open Source.Expansion (Segment)
open Single.Pressure (Small Power)
open Source (quadratic quadratic_nonneg)
open Equator.Quiet.Profile.Insertion (cut_mem cut_compact cut_one cut_zero cut_smooth)
open Source.Motion (quadratic_norm)
open Optics (Constants)
variable {R T j e σ : ℝ}
variable {w : Window}

def radial (t : ℝ) (y : Point 2) := Source.quadratic (exp (-t) • y)

theorem radial_nonneg (t : ℝ) (y : Point 2) : 0 ≤ radial t y := quadratic_nonneg _

theorem radial_le (ht : 0 ≤ t) (y : Point 2) : radial t y ≤ ‖y‖^2 := by
  refine (quadratic_norm _).trans (pow_le_pow_left₀ (norm_nonneg _) ?_ _)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr ht))

theorem radial_continuous (t : ℝ) : Continuous (radial t) :=
  (Equator.Quiet.Sphere.smooth_radius.continuous.div_const _).comp
    (show Continuous (fun y : Point 2 => exp (-t) • y) by fun_prop)

theorem radial_zero (ht : 0 ≤ t) : radial t 0 = 0 :=
  le_antisymm (by simpa using radial_le ht 0) (radial_nonneg ..)

def cap (F : Frame) (R t σ : ℝ) (y : Point 2) :=
  cut R y * value F t (σ * radial t y)

theorem cap_eq (F : Frame) (w : Window) (t σ : ℝ) :
    cap F w.f t σ = Single.field F w t σ 0 := by
  funext y
  simp only [cap,Single.field,Frame.source,Single.length,Single.window,add_zero,
    value,Source.Motion.D,Source.Motion.Q,radial]

theorem cap_positive (h : Optics.Constants F.ν B) (hr : 0 < R) (ht : 0 ≤ t) (hs : 0 ≤ σ) :
    PositiveSource (cap F R t σ) (B^2) := by
  have hk : HasCompactSupport (cap F R t σ) := (cut_compact hr).mul_right
  have hc : Continuous (cap F R t σ) := by
    have hg : Continuous (fun x => gain F.ν F.t (exp x)) :=
      continuous_iff_continuousAt.mpr fun r =>
        (Source.Insertion.gain_hasDerivAt_exp h.free _ r).continuousAt
    exact (cut_smooth R).continuous.mul (hg.comp (continuous_const.add
      ((continuous_const.add (continuous_const.mul (radial_continuous t))).log
        fun y => (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hs (radial_nonneg _ y))).ne')))
  refine ⟨⟨hc.integrable_of_hasCompactSupport hk,hk⟩,fun y =>
    ⟨mul_nonneg (cut_mem ..).1 (value_pos ..).le,?_⟩⟩
  exact (mul_le_of_le_one_left (value_pos ..).le (cut_mem ..).2).trans
    (value_le h ht (mul_nonneg hs (radial_nonneg ..)))

theorem norm_square (hy : ‖y‖ ≤ 1) : ‖y‖^2 ≤ ‖y‖^(1/2:ℝ) := by
  by_cases hz : y = 0
  · simp [hz]
  rw [← rpow_natCast]
  exact rpow_le_rpow_of_exponent_ge (by positivity) hy (by norm_num)

theorem cap_regular (h : Optics.Constants F.ν B) (hr : 1 ≤ R) (ht : 0 ≤ t) (hs : 0 ≤ σ)
    (y : Point 2) (hy : ‖y‖ ≤ 1) :
    |cap F R t σ y - cap F R t σ 0| ≤ (B*B^2*σ)*‖y‖^(1/2:ℝ) := by
  have hR := zero_lt_one.trans_le hr
  have hb := zero_lt_one.trans_le h.price.1
  simp only [cap,cut_one hR (hy.trans hr),cut_one hR
    (show ‖(0:Point 2)‖ ≤ R by simpa using hR.le),radial_zero ht,mul_zero,one_mul]
  rw [mul_assoc (B*B^2)]
  exact (value_change h ht (mul_nonneg hs (radial_nonneg ..))).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((radial_le ht y).trans (norm_square hy)) hs) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pressure
end
