module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pressure.Field.Chart
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A common unit majorant on a moving ball gives uniform mass control. -/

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

def unit (R η : ℝ) (y : Point 2) := η/R^3 * cut R y

structure Limit (B η J : ℝ) : Prop where
  positive : 0 < η
  small : η ≤ 1
  integral : η * (∫ y, cut 1 y) ≤ 1
  floor : 2*η ≤ floorCost B
  large : 1 ≤ J
  bound : 256*derivativeCost B ≤ J*η

theorem limit (hb : 1 ≤ B) : ∃ η J, Limit B η J := by
  let C := 1+∫ y, cut 1 y
  have hc : 1 ≤ C := le_add_of_nonneg_right (integral_nonneg fun y => (cut_mem ..).1)
  have hc' := zero_lt_one.trans_le hc
  let η := min C⁻¹ (floorCost B/2)
  have hp : 0 < η := lt_min (inv_pos.mpr hc') (half_pos (floor_pos hb))
  have hs : η ≤ C⁻¹ := min_le_left ..
  refine ⟨η,max 1 (256*derivativeCost B/η),hp,
    hs.trans (inv_le_one_of_one_le₀ hc),?_,?_,le_max_left ..,
    (div_le_iff₀ hp).mp (le_max_right ..)⟩
  · exact (mul_le_mul_of_nonneg_left (show ∫ y, cut 1 y ≤ C from
      le_add_of_nonneg_left zero_le_one) hp.le).trans
      ((mul_le_mul_of_nonneg_right hs hc'.le).trans_eq (inv_mul_cancel₀ hc'.ne'))
  · linarith only [show η ≤ floorCost B/2 from min_le_right ..]

variable {η J : ℝ}

theorem Limit.unit_bound (h : Limit B η J) (hr : 1 ≤ R) (y : Point 2) :
    unit R η y ≤ η*cut R y :=
  mul_le_mul_of_nonneg_right (div_le_self h.positive.le (one_le_pow₀ hr)) (cut_mem ..).1

theorem Limit.majorant (h : Limit B η J) (hr : 1 ≤ R) : Single.Pressure.Small (unit R η) := by
  have hp := zero_lt_one.trans_le hr
  have he := h.positive
  have hc : Continuous (unit R η) := continuous_const.mul (cut_smooth R).continuous
  have hk : HasCompactSupport (unit R η) := (cut_compact hp).mul_left
  refine ⟨⟨⟨hc.integrable_of_hasCompactSupport hk,hk⟩,fun y =>
    ⟨mul_nonneg (by positivity) (cut_mem ..).1,(h.unit_bound hr y).trans
      ((mul_le_of_le_one_right he.le (cut_mem ..).2).trans h.small)⟩⟩,?_⟩
  have hi : (∫ y, cut R y) = R^3 * ∫ y, cut 1 y := by
    simp only [Equator.Quiet.Profile.Insertion.cut_scale hp]
    rw [Measure.integral_comp_smul,show Module.finrank ℝ (Point 2) = 3 by simp [Point],
      abs_inv,abs_pow,abs_of_pos (inv_pos.mpr hp),smul_eq_mul,← inv_pow,inv_inv]
  unfold unit
  rw [integral_const_mul,hi,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero 3 hp.ne')]
  exact h.integral

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pressure
end
