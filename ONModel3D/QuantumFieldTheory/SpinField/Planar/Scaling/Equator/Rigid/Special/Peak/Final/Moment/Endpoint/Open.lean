module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Endpoint.Mark
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Reset a marked point at a larger aperture with its full small-radius gain. -/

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

namespace Endpoint

variable {B H M b l q r X p' : ℝ} {S : Schedule F.ν B} {z : Site}

open Moment.Trial (Run)
open Equator.Quiet.Profile.Insertion (Pricing Rate)
open Equator.Quiet.Profile.Price (Paid)

variable {ν : Construction.Mesh.Grid.Law} {j : Site} {d e V : ℝ}

variable {f' : Point 2 → ℝ} {mode : Mode} {flag : Bool}


theorem point_opened (h : Line F S a l q X b u v z f 0 ω) (hf : PositiveSource f' B)
    (hr : r ∈ Icc l b) (j : Site) :
    Paid (F.region j (S.T.margin*b)) (F.site f')
      (f' (F.position j) • F.point (F.position j) -
       f' (F.position j) • Source.Expansion.spin F r j f')
      (cash S*b^(-(5:ℝ))*r^(S.σ/2)) := by
  have hb := h.range.1.1
  have hi := h.ready.positive.trans_le hr.1
  have he := h.ready.extend hr.1 (by linarith only [hr.2,h.range.2])
  have hu : r ≤ S.T.margin*b := by
    linarith only [S.T.margin_mul hb.le,hr.2,hb]
  have hj := ((he.paid_opened hf j).extend (F.region_mono j hu)).smul (f' (F.position j))
  rw [← smul_sub]
  refine hj.mono ?_
  rw [abs_of_nonneg (hf.range _).1,← mul_assoc]
  have hp := add_pos S.P.opening_pos S.P.crossing_pos
  have hc : S.P.opening + S.P.crossing ≤ S.P.magnetic :=
    le_add_of_nonneg_right (mul_nonneg S.P.wall.pos.le S.P.spin.positive.le)
  have hs := (mul_le_mul (hf.range (F.position j)).2 hc hp.le S.field).trans (charge (S := S))
  exact mul_le_mul (hs.trans (le_mul_of_one_le_right cash_nonneg
    (one_le_rpow_of_pos_of_le_one_of_nonpos hb h.range.1.2 (by norm_num))))
    (rpow_le_rpow_of_exponent_ge hi (hr.2.trans h.range.1.2)
      (by linarith only [S.exponent.2,S.T.E.test.small]))
      (rpow_nonneg hi.le _) (mul_nonneg cash_nonneg (rpow_nonneg hb.le _))

theorem reset (h : Line F S a l q X b u v z f 0 ω) (hj : j ∈ ({0,z} : Finset Site))
    (hf : PositiveSource f' B) (hs : Source.Cloud.Regular f' (F.position j) S.σ S.H b)
    (hw : t ∈ Icc l b) (hr : r ∈ Icc l b) (flag : Bool) :
    Paid (F.region j (S.T.margin*b)) (F.site f')
      (sensor F a t j ω flag f' - replace F a t r j ω flag f')
      (cash S*b^(-(5:ℝ))*r^(S.σ/2)) := by
  cases flag
  · have hu := Source.Expansion.comparison h.slice h.ready rfl h.small S.exponent h.slow
      S.edge S.pos hf S.holder hs (h.unit j hj) hw
    exact (hu.2 _ hr).mono (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right fee (rpow_nonneg h.range.1.1.le _))
      (rpow_nonneg (h.ready.positive.le.trans hr.1) _))
  exact point_opened h hf hr j

theorem wall_bound (h : Line F S a l q X b u v z f 0 ω) (hj : j ∈ ({0,z} : Finset Site))
    (hq : q ≤ 1/8) (hf : PositiveSource f' B)
    (hs : Source.Cloud.Regular f' (F.position j) S.σ S.H b)
    (hw : t ∈ Icc l b) (flag : Bool) :
    Paid (F.region j (S.T.margin*b)) (F.site f') (sensor F a t j ω flag f')
      (cash S*b^(-(4:ℝ))) :=
  (marked h hj hq hf hs hw flag).mono
    (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge h.range.1.1 h.range.1.2
      (neg_le_neg (exponent_le flag))) cash_nonneg)

end Endpoint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
