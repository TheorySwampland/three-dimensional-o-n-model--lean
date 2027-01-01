module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Guard.Fixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Use a common price on both contracted and uncontracted fields. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame CompactSource)
open Source.Expansion (affine vary)
open Source.Lattice (Window)
open Source.Insertion (cov drift driveTest coefficient)

variable {F : Frame} {w : Window} {f g k ω b W : Point 2 → ℝ} {x : Point 2}
    {J : Site → ℝ} {i : Fin 3} {a t u v : ℝ}

open Source.Expansion (Series)
open Interpolate (Controlled Increment)
variable {C D p K L ε : ℝ}

open Equator.Quiet.Profile.Insertion (PositiveSource)
open Source.Expansion (Schedule Line)

namespace Guard

variable {B H M b l q r X p' : ℝ} {S : Schedule F.ν B} {z : Site}

open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Equator.Quiet.Profile.Insertion.Frame.Shell (δ)

variable {G : Primitive.Control} {Y : Shell F.ν B G} {R : ℝ}


open Moment.Trial (Length SourceData Budget schedule hole stage coupled source_zero regular)
open Source.Cloud (leg)
open Equator.Quiet.Profile.Insertion (cut_zero)
open Variation (Power)

variable {c : Point 2}


open Equator.Quiet.Profile.Price (Paid)

def price (F : Frame) (R : ℝ) (z : Site) := R^30 * Trial.radius F z ^ (-(4:ℝ))

theorem price_nonneg (F : Frame) (R : ℝ) (z : Site) : 0 ≤ price F R z :=
  mul_nonneg (by positivity) (rpow_nonneg (le_min zero_le_one (norm_nonneg _)) _)

variable {U : ℝ}
theorem cost (hr : Budget Y C H R) (hu : Power R 18 U)
    (hz : 0 < Trial.radius F z) :
    U * (Trial.hole F Y z)^(-(4:ℝ)) ≤ price F R z := by
  have hp := Y.fraction.1
  have hm : Power R 1 Y.μ⁻¹ := Power.base hr.base (inv_pos.mpr hp).le hr.gap
  have hh := ((hu.mul (hm.pow 4)).weaken (by norm_num : 18+1*4 ≤ 30)).bound
  rw [Trial.hole,mul_rpow hp.le hz.le,← mul_assoc,rpow_neg hp.le,
    show Y.μ^(4:ℝ)=Y.μ^(4:ℕ) by norm_cast,← inv_pow]
  exact mul_le_mul_of_nonneg_right hh (rpow_nonneg hz.le _)

variable (h : Packet F Y w M a q p C l) (hh : 0 ≤ H) (hB : 1 ≤ B)
    (hf : SourceData f g B H) (hs : Length F w ω M p R)
    (hz : w.a ≤ ‖F.position z‖) (hz' : ‖F.position z‖ ≤ 4*w.L) (hc : ‖F.position z‖ ≤ R)
    (hr : Budget Y C H R)
include h hh hB hf hs hz hz' hc hr

theorem wall (ht : t ∈ Icc (0:ℝ) 1) :
    let d := δ * Trial.radius F z
    let f' := affine f g t
    Paid (F.region 0 d) (F.site f') (leg F a w.u 0 f' ω) (price F R z) ∧

    Paid (F.region z d) (F.site f') (leg F a w.v z f' ω) (price F R z) ∧
    Paid (F.region z d) (F.site f') (F.point (F.position z)) (price F R z) := by
  intro d f'
  have hB' := zero_le_one.trans hB
  have hl := Endpoint.actual_line h hB' hh hf hs hz hz' hc
  have hy : q ≤ 1/8 := by
    linarith only [show q ≤ Y.σ/2 from hl.slow,Y.reserve,Y.small.2]
  have hd : (schedule Y hB' hh (C*R^12) (F.mass f)).T.margin*Trial.hole F Y z = d := by
    change Y.T.margin * (Y.μ * _) = _
    rw [← mul_assoc,Y.ratio]
  have hx : 0 < Trial.radius F z := lt_min zero_lt_one ((limits h).1.1.trans_le hz)
  have hg := cost hr (Endpoint.power hr h.budget hB' hh (F.mass f)) hx
  have hj := regular hf hh ht (show Y.σ ≤ 1/8 by linarith only [Y.reserve,Y.small.2])
    (stage h hz).2.2.1
  rw [← hd]
  refine ⟨(Endpoint.wall_bound hl (by simp) hy (hf.uniform _ ht)
    (hj 0) hl.left false).mono hg,(Endpoint.wall_bound hl (by simp) hy (hf.uniform _ ht)
    (hj z) hl.right false).mono hg,?_⟩

  have hm := Y.P.magnetic_pos
  have hp := Power.base hr.base hm.le ((le_mul_of_one_le_left hm.le hB).trans
    ((le_abs_self _).trans hr.point))
  exact (Endpoint.magnetic hl (hf.uniform _ ht) z).mono
    ((mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge hl.range.1.1
      hl.range.1.2 (by norm_num : -(4:ℝ) ≤ -(3/4:ℝ))) hm.le).trans
      (cost hr (hp.weaken (by norm_num : 1 ≤ 18)) hx))

end Guard

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
