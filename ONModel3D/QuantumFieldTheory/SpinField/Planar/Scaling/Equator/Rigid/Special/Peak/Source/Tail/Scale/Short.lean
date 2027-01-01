module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Scale.Cost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The interpolation order and the polynomial price are independent of the moving correction. Absorb the squared prices in the small spare power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource CompactSource Edge cut cut_one cut_zero cut_mem)
open Equator.Quiet.Profile.Price (Paid Hole)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed (Observable)
open Expansion (Series Schedule Segment Line affine raw adjusted weighted response)
open scoped Topology
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : Frame} {B C D E K L M N R T H A q b d p a l r x u v w ε σ κ t : ℝ}
    {f g ω : Point 2 → ℝ} {z : Site} {P : Pricing F.ν B}
    {S : Schedule F.ν B}


namespace Scale

variable {s : Schedule ν B} {y : ℝ}

theorem squared (h : 0 ≤ s.C) (hy : 1 ≤ y) (k : ℝ) :
    8*(stretch s y).high^2*k^2 ≤ 8*s.high^2*k^2*y^2 := by
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (high_nonneg (s := stretch s y) h) (high h hy) 2)
    (by norm_num : (0:ℝ) ≤ 8)) (sq_nonneg k)) ?_
  exact le_of_eq (by ring)

def unit (s : Schedule ν B) (b : ℝ) := s.full*b^(-(4:ℝ))

def charge (s : Schedule ν B) (b : ℝ) := s.N*unit s b*unit s b*s.M^2

theorem unit_le (s : Schedule ν B) (hy : 1 ≤ y) (hb : 0 < b) :
    unit (stretch s y) b ≤ unit s b*y :=
  (mul_le_mul_of_nonneg_right (full s hy) (rpow_nonneg hb.le (-(4:ℝ)))).trans_eq
    (by unfold unit; ring)

theorem charge_le (s : Schedule ν B) (hy : 1 ≤ y) (hb : 0 < b) :
    charge (stretch s y) b ≤ charge s b*y^2 := by
  have hn := s.separate
  have hp := zero_le_one.trans hy
  have ha : 0 ≤ unit s b := mul_nonneg s.full_nonneg (by positivity)
  have hi : 0 ≤ unit (stretch s y) b := mul_nonneg (stretch s y).full_nonneg (by positivity)
  change s.N*unit (stretch s y) b*unit (stretch s y) b*s.M^2 ≤ _
  refine le_trans (show _ ≤ s.N*(unit s b*y)*(unit s b*y)*s.M^2 by
    gcongr <;> exact unit_le s hy hb) ?_
  exact le_of_eq (by unfold charge; ring)

theorem absorb_square (hε : 0 < ε) (D : ℝ) :
    ∀ᶠ R : ℝ in atTop, D*(R^ε)^2 ≤ R^(3*ε) := by
  filter_upwards [absorb (show ε*(2:ℕ) < 3*ε by push_cast; linarith only [hε]) D,
    eventually_gt_atTop (0:ℝ)] with R hh hr
  rw [← rpow_mul_natCast hr.le]
  exact hh

theorem short (h : 0 ≤ s.C) (hb : 0 < b) (hε : ε ∈ Ioc (0:ℝ) (1/1000))
    (ha : 30 ≤ A*(s.σ/2)) :
    ∀ᶠ R : ℝ in atTop, Short (stretch s (R^ε)) b ε A R ∧
      unit (stretch s (R^ε)) b ≤ R^(2*ε) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),absorb_square hε.1 (8*s.high^2*s.M^2),
    absorb_square hε.1 (8*s.high^2*(turn s.P s.M)^2),
    absorb_square hε.1 (s.error*b^(-(10:ℝ))),absorb_square hε.1 (charge s b),
    absorb (show ε < 2*ε by linarith only [hε.1]) (unit s b)] with R hR hc ht he hd hu
  have hy := one_le_rpow hR hε.1.le
  refine ⟨⟨hR,ha,hε,?_,(squared h hy _).trans ht,?_,(charge_le s hy hb).trans hd⟩,
    (unit_le s hy hb).trans hu⟩
  · rw [Schedule.ceiling,zero_mul,add_zero]
    exact (squared h hy _).trans hc
  exact (mul_le_mul_of_nonneg_right (error s hy) (rpow_nonneg hb.le (-(10:ℝ)))).trans
    (by rw [mul_right_comm]; exact he)

end Scale

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
