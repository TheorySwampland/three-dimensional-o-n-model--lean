module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Endpoint.Open
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Comparison at a common scale for every choice of one or two point insertions. -/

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


theorem error (h : Line F S a l q X b u v z f 0 ω) (hq : q ≤ 1/8) (hf : PositiveSource f' B)
    (hs : ∀ j ∈ ({0,z} : Finset Site), Source.Cloud.Regular f' (F.position j) S.σ S.H b)
    (hp : F.Pairing f' z (S.T.margin*b) (S.T.margin*b) S.N)
    (hr : r ∈ Icc l b) (mode : Mode) :
    |pair F a u v z f' ω mode - moved F a u v r z f' ω mode| ≤
      3*S.N*cash S*cash S*b^(-(10:ℝ))*r^(S.σ/2) := by
  have hx := wall_bound h (j := 0) (by simp) hq hf (hs 0 (by simp)) h.left mode.1
  have hy := wall_bound h (j := z) (by simp) hq hf (hs z (by simp)) h.right mode.2
  have hu := reset h (j := 0) (by simp) hf (hs 0 (by simp)) h.left hr mode.1
  have hv := reset h (j := z) (by simp) hf (hs z (by simp)) h.right hr mode.2
  have he := Source.Cloud.cov_error hp hx hy hu hv
  rw [Real.dist_eq] at he
  refine he.trans ?_
  have hi := h.ready.positive.trans_le hr.1
  have ht := h.range.1.1
  have hc := cash_nonneg (S := S)
  have hn := S.separate
  let C := cash S*b^(-(5:ℝ))
  have hc' : 0 ≤ C := mul_nonneg hc (rpow_nonneg ht.le _)
  have ha : cash S*b^(-(4:ℝ)) ≤ C :=
    mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge ht h.range.1.2 (by norm_num)) hc

  have hk := mul_le_of_le_one_right hc'
    (rpow_le_one hi.le (hr.2.trans h.range.1.2) (half_pos S.exponent.1).le)
  have hv' : 0 ≤ C*r^(S.σ/2) := by positivity
  refine (add_le_add (mul_le_mul_of_nonneg_left ha (mul_nonneg hn hv'))
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add hk ha) hn) hv')).trans_eq ?_
  rw [show b^(-(10:ℝ)) = (b^(-(5:ℝ)))^2 by rw [sq,← rpow_add ht]; norm_num]
  unfold C
  ring

theorem comparison (h : Moment.Trial.Run F S a l q X b u v z f g ω K) (hq : q ≤ 1/8)
    (hr : r ∈ Icc l b) (ht : t ∈ Icc (0:ℝ) (1/2)) (e : Mode) :
    |moved F a u v r z (affine f g (t/2)) ω e - pair F a u v z (affine f g (t/2)) ω e| ≤
      3*S.N*cash S*cash S*b^(-(10:ℝ))*r^(S.σ/2) := by
  rw [abs_sub_comm]
  exact error h.line hq (h.positive t ht) (h.smooth t ht) (h.paired t ht) hr e

end Endpoint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
