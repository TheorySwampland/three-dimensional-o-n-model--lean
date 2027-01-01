module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Stamp.Rescale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Normalize a compact nonlocal direction by a polynomial in its
support and local oscillation. Its two positive parts then have the
fourth-power decay needed for a mixture estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Stamp

open Real Set Metric Critical NonGaussian Stress.Fixed MeasureTheory Filter
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame cut cut_zero cut_smooth cut_compact CompactSource PositiveSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point radius)
open Source.Lattice (Window)
open Source.Insertion (drive driveTest)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {G : Primitive.Control}
    {F : Frame} {w : Window} {A B C D K R L m a q p l M H ρ : ℝ}
    {Y : Shell F.ν A G} {ω f g : Point 2 → ℝ} {c x y z : Point 2}

structure Signed (g : Point 2 → ℝ) (R : ℝ) : Prop where
  unit : 1 ≤ R
  support : ∀ y, g y ≠ 0 → depth y ≤ R
  bound : ∀ y, |g y| ≤ R
  holder : ∀ y z, dist y z ≤ 1 → |g y-g z| ≤ R*dist y z^(1/8:ℝ)

structure Positive (g : Point 2 → ℝ) : Prop where
  source : PositiveSource g 1
  spread : ∀ y, g y ≤ (depth y^4)⁻¹
  holder : ∀ y z, dist y z ≤ 1 → |g y-g z| ≤ dist y z^(1/8:ℝ)

theorem Signed.neg (h : Signed g R) : Signed (-g) R := by
  refine ⟨h.unit,fun y hy => h.support _ (by simpa using hy),fun y => ?_,fun y z hd => ?_⟩
  · simpa only [Pi.neg_apply,abs_neg] using h.bound y
  rw [Pi.neg_apply,Pi.neg_apply,neg_sub_neg,abs_sub_comm]
  exact h.holder y z hd

def pos (g : Point 2 → ℝ) (R : ℝ) (y : Point 2) := max (g y) 0/R^5

theorem Signed.part (h : Signed g R) : Positive (pos g R) := by
  have hr := zero_lt_one.trans_le h.unit
  have ht (y : Point 2) : 0 ≤ pos g R y := div_nonneg (le_max_right ..) (by positivity)
  have hl : HasCompactSupport (pos g R) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0:Point 2) R) (fun y hy => ?_)
    have hz : g y = 0 := not_ne_iff.mp fun he => hy (by
      rw [mem_closedBall,dist_zero_right]
      exact (le_add_of_nonneg_left zero_le_one).trans (h.support y he))
    simp only [pos,hz,max_self,zero_div]
  have he (y) : pos g R y ≤ (depth y^4)⁻¹ := by
    by_cases hb : g y = 0
    · simp only [pos,hb,max_self,zero_div]
      positivity
    rw [pos,div_le_iff₀ (by positivity),inv_mul_eq_div,le_div_iff₀ (pow_pos (depth_pos y) 4)]
    exact (mul_le_mul (max_le ((le_abs_self _).trans (h.bound y)) hr.le)
      (pow_le_pow_left₀ (depth_pos y).le (h.support y hb) 4)
      (by positivity) hr.le).trans_eq (by ring)
  have hc := regular_continuous h.holder
  have hq : Continuous (pos g R) := (hc.max continuous_const).div_const _
  refine ⟨⟨⟨hq.integrable_of_hasCompactSupport hl,hl⟩,fun y =>
    ⟨ht _,(he y).trans (inv_le_one_of_one_le₀ (one_le_pow₀ (depth_one _)))⟩⟩,he,?_⟩
  intro y z hd
  rw [pos,pos,← sub_div,abs_div,abs_of_pos (by positivity : 0 < R^5),div_le_iff₀ (by positivity),
    mul_comm _ (R^5)]
  exact (abs_max_sub_max_le_abs ..).trans ((h.holder y z hd).trans
    (mul_le_mul_of_nonneg_right (le_self_pow₀ h.unit (by decide)) (by positivity)))

theorem Signed.split (h : Signed g R) :
    ∃ u v : Point 2 → ℝ, Positive u ∧ Positive v ∧ g = (R^5) • (u-v) := by
  refine ⟨_,_,h.part,h.neg.part,?_⟩
  have hr := zero_lt_one.trans_le h.unit
  funext y
  rw [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,pos,pos,Pi.neg_apply,← sub_div,
    mul_div_cancel₀ _ (by positivity : R^5 ≠ 0)]
  rcases le_total 0 (g y) with hy|hy
  · rw [max_eq_left hy,max_eq_right (neg_nonpos.mpr hy),sub_zero]
  rw [max_eq_right hy,max_eq_left (neg_nonneg.mpr hy),zero_sub,neg_neg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Stamp
end
