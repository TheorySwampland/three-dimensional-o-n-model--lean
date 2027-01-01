module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Source.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Unit.Band
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The new unit is taken past the last active direction. All
integrated annular field prices then obey the summable majorant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Field

open Real Set Metric Critical NonGaussian Stress.Fixed MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut PositiveSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {w : Window}
    {A B L ρ K M a δ ε t : ℝ} {x y c : Point 2} {f g ω : Point 2 → ℝ}
    {G : Primitive.Control}

variable {H M' d m r b k σ : ℝ} {z : Site}

theorem sparse (h : Optics.Constants F.ν K) (e : Shape 1 ρ L c ω)
    (hr : Range 1 ρ L c x m) (hw : 1 ≤ w.f) (hn : 0 ≤ g) (ht : t ∈ Icc (0:ℝ) 1)
    (hb : 1 ≤ B) (hc : 4*depth c ≤ B) (he : expense K L ≤ B)
    (hg : ∀ y, B ≤ ‖y‖ → light g y) : Unit.Sparse B (F.source (cut w.f) ω + t • g) := by
  intro s hs y hy
  have hp := zero_lt_one.trans_le hb
  have hu := zero_lt_one.trans_le hs
  have hi : B ≤ B*s := le_mul_of_one_le_right hp.le hs
  have hk := hp.trans_le hi
  have hv := remote h e hr hw hn ht (hc.trans hi) ((half_le_self hk.le).trans hy)
    (hg _ (hi.trans hy))
  refine (mul_le_mul_of_nonneg_left hv.1 (pow_nonneg hk.le 3)).trans ?_
  rw [mul_left_comm,← rpow_natCast,← rpow_add hk,
    show ((3:ℕ):ℝ) + -(17/4) = -5/4 by push_cast; ring,mul_rpow hp.le hu.le,← mul_assoc]
  refine mul_le_of_le_one_left (rpow_nonneg hu.le _) ?_
  rw [show (-5/4:ℝ) = -(5/4) by ring,rpow_neg hp.le,← div_eq_mul_inv,
    div_le_one (rpow_pos_of_pos hp _)]
  exact he.trans ((rpow_one _).symm.trans_le (rpow_le_rpow_of_exponent_le hb (by norm_num)))

theorem far_test (hg : Test 1 x g) (hx : 4*depth x ≤ B) :
    ∀ y, B ≤ ‖y‖ → light g y := by
  intro y hy
  apply test_light hg
  rw [dist_eq_norm]
  unfold depth at hx
  linarith only [hx,hy,norm_le_norm_sub_add y x,norm_nonneg x]

theorem by_test (hg : Test 1 x g)
    (hr : 10^10 ≤ r) (hx : r ≤ 2*(1+dist (F.position z) x))
    (y : Point 2) (hy : dist y (F.position z) ≤ r/10^5) : light g y := by
  apply test_light hg
  linarith only [hr,hx,hy,dist_triangle (F.position z) y x,dist_comm (F.position z) y]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Field
end
