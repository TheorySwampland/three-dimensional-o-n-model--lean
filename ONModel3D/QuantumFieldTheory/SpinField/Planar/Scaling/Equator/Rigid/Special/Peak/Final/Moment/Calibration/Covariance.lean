module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Calibration.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The point and scalar projected costs combine without a second counterterm factor. All constants are independent of the sensor position. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Calibration

open Real Set Stress.Fixed Critical NonGaussian MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Lattice (Window)
open Asymmetric (Decay vacuum)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {G : Primitive.Control}
    {A B M a q p D l m e K C δ R u v σ d H : ℝ} {w : Window} {c : Point 2}
    {z : Site} {f g ω : Point 2 → ℝ}
open Source.Cloud (leg)
open Source.Insertion (cov)
variable {r T U V X L : ℝ}
open Equator.Quiet.Profile.Price (Paid)
variable {b W k n : ℝ} {S : Shell F.ν B G}

def fee (S : Shell ν B G) (b U δ T W : ℝ) :=
  max 1 (S.D * Fee.point S b * bound S b U δ T W)

theorem local_cov (h : Fee.Stage F S w M a q p D l b U δ) (hf : PositiveSource f B)
    (hh : 1 ≤ H) (hc : |F.correction 1 z ω| ≤ H*a) (hv : v ∈ Icc l w.u)
    (hd : Decay S.σ A c f) (ha : 1 ≤ A)
    (hk : 10^10 ≤ ‖F.position z‖) (h₁ : ‖F.position z‖ ≤ 4*w.L)
    (ht : 1 ≤ T) (hl : Fee.bound S b A ≤ T*A)
    (hw : 10^10 ≤ W) (hg : ∀ r ≥ W, G.cost*10^33 ≤ r^δ) :
    |cov F f (F.point 0) (leg F a v z f ω)| ≤ fee S b U δ T W*A^4*H*
      (min ‖F.position z‖ (depth (F.position z-c)))^(-3+2*δ) := by
  have hp := point h hf hk
  have he := paid h hf hh hc hv hd ha hk h₁ ht hl hw hg
  have hr := Fee.pair h.toPacket hf h.separation
    (show 10^8 ≤ ‖F.position z‖ by linarith only [hk]) le_rfl
  have hu := hr.cov hp he
  have hx := zero_lt_one.trans_le hh
  have hi := zero_lt_one.trans_le ha
  have h₀ : 0 < ‖F.position z‖ := by linarith only [hk]
  have hv' : 0 < depth (F.position z-c) := by unfold depth; positivity
  have hm := mul_le_mul_of_nonneg_right
    (show S.D * Fee.point S b * bound S b U δ T W ≤ fee S b U δ T W from le_max_right ..)
    (show 0 ≤ A^4*H*(min ‖F.position z‖ (depth (F.position z-c)))^(-3+2*δ) by positivity)
  refine hu.trans (le_trans ?_ (hm.trans_eq ?_))
  · exact le_of_eq (by ring)
  ring

theorem amount (ht : 1 ≤ T) (hK : 1 ≤ K) (hC : 1 ≤ C) (ha : 1 ≤ A) :
    K*A^C ≤ T*K^2*A^(4+2*C) ∧ T*A^4*(K*A^C)^2 = T*K^2*A^(4+2*C) := by
  have hp := zero_lt_one.trans_le ha
  have hh := zero_lt_one.trans_le hK
  refine ⟨mul_le_mul ((show K ≤ K^2 by nlinarith only [hK]).trans
    (le_mul_of_one_le_left (sq_nonneg _) ht))
    (rpow_le_rpow_of_exponent_le ha (by linarith only [hC])) (by positivity)
    (by have := zero_lt_one.trans_le ht; positivity),?_⟩
  rw [rpow_add hp,mul_comm (2:ℝ) C,rpow_mul hp.le,mul_pow]
  norm_num
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Calibration
end
