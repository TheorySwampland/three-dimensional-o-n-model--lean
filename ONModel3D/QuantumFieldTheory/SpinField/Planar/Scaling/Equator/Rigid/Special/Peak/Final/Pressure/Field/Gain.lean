module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Optics.Constants
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pressure.Line.Segment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Motion.Tube
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The positive profile and its uniform first derivative in the scalar chart parameter. -/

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

def value (F : Frame) (t e : ℝ) := gain F.ν F.t (exp (t+log (1+e)))
def speed (F : Frame) (t e : ℝ) :=
  -codim F.ν (F.t+(t+log (1+e))) * value F t e / (1+e)

def floorCost (B : ℝ) := ((exp 1)^3)⁻¹ * B⁻¹

theorem floor_pos (hb : 1 ≤ B) : 0 < floorCost B := by
  have := zero_lt_one.trans_le hb
  unfold floorCost
  positivity

theorem value_pos (F : Frame) (t e : ℝ) : 0 < value F t e :=
  gain_pos (exp_pos _)

theorem value_zero (F : Frame) (t : ℝ) :
    value F t 0 = gain F.ν F.t (exp t) := by simp [value]

theorem value_lower (h : Optics.Constants F.ν B) (ht : t ∈ Icc (0:ℝ) 1) :
    floorCost B ≤ value F t 0 := by
  rw [value_zero,gain,log_exp]
  have hb := zero_lt_one.trans_le h.price.1
  have hi := one_div_le_one_div_of_le (pow_pos (exp_pos _) 3)
    (pow_le_pow_left₀ (exp_pos t).le (exp_le_exp.mpr ht.2) 3)
  rw [one_div,one_div] at hi
  exact mul_le_mul hi (h.price.2 _ _ ht.1).1 (by positivity) (by positivity)

theorem value_le (h : Optics.Constants F.ν B) (ht : 0 ≤ t) (he : 0 ≤ e) :
    value F t e ≤ B^2 := by
  have hp := one_le_exp (add_nonneg ht (log_nonneg (le_add_of_nonneg_right he : 1 ≤ 1+e)))
  have hi : (1+‖(0:Point 2)‖)^2 ≤ 1 * exp (t+log (1+e)) := by simpa using hp
  simpa [value] using h.price.gain_le le_rfl hi F.t

theorem value_deriv (h : Optics.Constants F.ν B) (t : ℝ) (he : 0 ≤ e) :
    HasDerivAt (value F t) (speed F t e) e := by
  have hn : 0 < 1+e := by positivity
  have hi := (Source.Insertion.gain_hasDerivAt_exp h.free F.t (t+log (1+e))).comp e
    ((((hasDerivAt_id' e).const_add 1).log hn.ne').const_add t)
  refine hi.congr_deriv ?_
  unfold speed value
  ring

theorem speed_bound (h : Optics.Constants F.ν B) (ht : 0 ≤ t) (he : 0 ≤ e) :
    |speed F t e| ≤ B*B^2 := by
  have hb := zero_le_one.trans h.price.1
  rw [speed,abs_div,abs_of_pos (show 0 < 1+e by positivity),abs_mul,abs_neg,
    abs_of_pos (value_pos ..)]
  have hv := value_pos F t e
  exact (div_le_self (by positivity) (le_add_of_nonneg_right he)).trans
    (mul_le_mul (h.slope _) (value_le h ht he) (value_pos ..).le hb)

theorem value_change (h : Optics.Constants F.ν B) (ht : 0 ≤ t) (he : 0 ≤ e) :
    |value F t e - value F t 0| ≤ B*B^2*e := by
  have hm := (convex_Icc (0:ℝ) e).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x (hx : x ∈ Icc (0:ℝ) e) => (value_deriv h t hx.1).hasDerivWithinAt)
    (fun x (hx : x ∈ Icc (0:ℝ) e) => (Real.norm_eq_abs _).le.trans (speed_bound h ht hx.1))
    (left_mem_Icc.mpr he) (right_mem_Icc.mpr he)
  simpa only [Real.norm_eq_abs,sub_zero,abs_of_nonneg he] using hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pressure
end
