module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pressure.Field.Unit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Normalize a direction with at most quartic growth and quadratic vanishing at the origin. -/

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
variable {η J : ℝ}

structure Input (R η : ℝ) (g : Point 2 → ℝ) : Prop where
  compact : CompactSource g
  bound : ∀ y, |g y| ≤ unit R η y
  local_bound : ∀ y, ‖y‖ ≤ 1 → |g y| ≤ ‖y‖^(1/2:ℝ)

def normal (R J : ℝ) (f : Point 2 → ℝ) (y : Point 2) :=
  (cut R y * f y)/(J*R^8)

theorem normalize (hb : 1 ≤ B) (h : Limit B η J) (hr : 1 ≤ R) (hf : Continuous f)
    (hi : ∀ y, |f y| ≤ derivativeCost B*max (‖y‖^2) (‖y‖^4)) :
    Input R η (normal R J f) := by
  have hR := zero_lt_one.trans_le hr
  have hJ := zero_lt_one.trans_le h.large
  have he := h.positive
  have hd := derivativeCost_pos hb
  have hc : Continuous (normal R J f) := ((cut_smooth R).continuous.mul hf).div_const _
  have hk : HasCompactSupport (normal R J f) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (4*R)) fun y hy => by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact le_of_not_gt fun h' => hy (by simp [normal,cut_zero hR h'.le])
  refine ⟨⟨hc.integrable_of_hasCompactSupport hk,hk⟩,fun y => ?_,fun y hy => ?_⟩
  · by_cases hy : 4*R ≤ ‖y‖
    · simp [unit,normal,cut_zero hR hy]
    have hh : max (‖y‖^2) (‖y‖^4) ≤ (4*R)^4 := by
      have hm := le_of_not_ge hy
      exact max_le ((pow_le_pow_left₀ (norm_nonneg _) hm 2).trans
        (pow_le_pow_right₀ (by linarith only [hr]) (by decide)))
        (pow_le_pow_left₀ (norm_nonneg _) hm 4)
    rw [normal,unit,abs_div,abs_of_pos (by positivity : 0 < J*R^8),abs_mul,
      abs_of_nonneg (cut_mem R y).1,mul_div_assoc,mul_comm (η/R^3)]
    refine mul_le_mul_of_nonneg_left ?_ (cut_mem ..).1
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    refine (mul_le_mul_of_nonneg_right ((hi y).trans
      (mul_le_mul_of_nonneg_left hh hd.le)) (by positivity : 0 ≤ R^3)).trans ?_
    exact le_trans (le_of_eq (by ring)) ((mul_le_mul h.bound
      (pow_le_pow_right₀ hr (show 7 ≤ (8:ℕ) by decide)) (by positivity)
      (by positivity)).trans_eq (by ring))
  have hl : derivativeCost B ≤ J*R^8 := by
    have h' := (mul_le_of_le_one_right hJ.le h.small).trans
      (le_mul_of_one_le_right hJ.le (one_le_pow₀ hr (n := 8)))
    linarith only [hd,h.bound,h']
  rw [normal,abs_div,abs_of_pos (by positivity : 0 < J*R^8),cut_one hR (hy.trans hr),
    one_mul,div_le_iff₀ (by positivity),mul_comm _ (J*R^8)]
  have ht : ‖y‖^4 ≤ ‖y‖^2 :=
    pow_le_pow_of_le_one (norm_nonneg _) hy (by decide)
  exact (hi y).trans (mul_le_mul hl ((max_eq_left ht).le.trans (norm_square hy))
    (by positivity) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pressure
end
