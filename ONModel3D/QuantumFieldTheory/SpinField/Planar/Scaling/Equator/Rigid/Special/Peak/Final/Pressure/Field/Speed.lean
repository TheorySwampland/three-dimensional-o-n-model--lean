module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pressure.Field.Gain
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A second-order estimate for the profile along the scalar curvature coordinate. -/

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

def derivativeCost (B : ℝ) := B*B^2+B*(B*B^2)+B*B^2

theorem derivativeCost_pos (hb : 1 ≤ B) : 0 < derivativeCost B := by
  have := zero_lt_one.trans_le hb
  unfold derivativeCost
  positivity

theorem speed_change (h : Optics.Constants F.ν B) (ht : 0 ≤ t) (he : 0 ≤ e) :
    |speed F t e - speed F t 0| ≤ derivativeCost B * e := by
  have hb := zero_le_one.trans h.price.1
  have hv := value_pos F t e
  have hn : 0 < 1+e := by positivity
  have hd : |codim F.ν (F.t+t) - codim F.ν (F.t+(t+log (1+e)))| ≤ B*e := by
    refine (h.change ..).trans (mul_le_mul_of_nonneg_left ?_ hb)
    rw [show F.t+t-(F.t+(t+log (1+e))) = -log (1+e) by ring,abs_neg,
      abs_of_nonneg (log_nonneg (le_add_of_nonneg_right he))]
    linarith only [log_le_sub_one_of_pos hn]
  have hx : speed F t e - speed F t 0 =
      ((codim F.ν (F.t+t) - codim F.ν (F.t+(t+log (1+e)))) * value F t e -
        codim F.ν (F.t+t) * (value F t e-value F t 0)) - e*speed F t e := by
    simp only [speed,add_zero,log_one,div_one]
    field_simp
    ring
  rw [hx]
  refine (abs_sub ..).trans ((add_le_add (abs_sub ..) le_rfl).trans ?_)
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos hv,abs_of_nonneg he]
  exact (add_le_add (add_le_add (mul_le_mul hd (value_le h ht he) hv.le (by positivity))
    (mul_le_mul (h.slope _) (value_change h ht he) (abs_nonneg _) hb))
    (mul_le_mul_of_nonneg_left (speed_bound h ht he) he)).trans_eq (by unfold derivativeCost; ring)

theorem second (h : Optics.Constants F.ν B) (ht : 0 ≤ t) (he : 0 ≤ e) :
    |value F t e - value F t 0 - speed F t 0 * e| ≤ derivativeCost B * e^2 := by
  have hm := (convex_Icc (0:ℝ) e).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x (hx : x ∈ Icc (0:ℝ) e) => ((value_deriv h t hx.1).sub
      ((hasDerivAt_id' x).const_mul (speed F t 0))).hasDerivWithinAt)
    (fun x (hx : x ∈ Icc (0:ℝ) e) => by
      rw [Real.norm_eq_abs,mul_one]
      exact (speed_change h ht hx.1).trans
        (mul_le_mul_of_nonneg_left hx.2 (derivativeCost_pos h.price.1).le))
    (left_mem_Icc.mpr he) (right_mem_Icc.mpr he)
  simp only [Real.norm_eq_abs,Pi.sub_apply,sub_zero,mul_zero,abs_of_nonneg he] at hm
  rw [sub_right_comm, sq, ← mul_assoc]
  exact hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pressure
end
