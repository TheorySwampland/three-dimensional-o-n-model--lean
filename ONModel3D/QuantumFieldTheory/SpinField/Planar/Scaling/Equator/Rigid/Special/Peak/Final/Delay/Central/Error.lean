module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Central.Aperture
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Quantify the covariance error of the intermediate marks and give a series
bound for their unnormalized covariance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame PositiveSource)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Strong (Placement)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp} {z : Peak.Sample} {r : Rates} {m : ℕ}
    {F : Frame} {w : Window} {B C R A b σ v K M : ℝ} {f : Point 2 → ℝ}

open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Rate Pricing Edge cut cut_zero cut_mem cut_one)
open Equator.Quiet.Profile.Price (Paid)
open Equator.Quiet.Profile.Transport
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Source.Representation
open Source.Expansion (Schedule affine Series actual corrected)
open Source.Insertion (cov)
open Source.Lattice (siteAt)

variable {q t l a d u H L E J N : ℝ} {x : Point 2} {g ω : Point 2 → ℝ}
    {Y Z : Observable} {j : Site}

variable {G : Rig F.ν}
open Equator.Quiet.Profile.Insertion
open Source.Expansion (counter_le counter_nonneg)
open Source.Cloud (cov_smul cov_sub)

open Source.Expansion (Leg Posted measured Segment)
variable {h₀ : ℝ}

namespace Aperture

variable (h : Aperture F w G a q t b d x u) (hk : Tariff G K)
include h hk

theorem error (hf : Local G f) :
    |reading F w a x f - probe F a x u f| ≤
      3*K^3*b^(-(10:ℝ))*u^(G.V.σ/2) := by
  have hp := h.pos
  have hu := h.range
  have hK := hk.pos
  have ho := G.V.exponent.2.trans G.V.T.E.test.small
  have he := G.V.exponent.1
  let R := K*b^(-(5:ℝ))
  have hR : 0 ≤ R := by unfold R; positivity
  have hr : u^(G.V.σ/2) ≤ 1 :=
    rpow_le_one hu.1.le hu.2 (half_pos he).le
  have hl := (h.left hk hf).mono (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_ge hp h.inside (by norm_num : -(5:ℝ) ≤ -(25/8:ℝ))) hK.le)
  have hm := (h.right hk hf).mono (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_ge hp h.inside (by norm_num : -(5:ℝ) ≤ -(3/4:ℝ))) hK.le)
  have hz := (h.scalar_error hf).mono (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hk.change (by positivity)) (rpow_nonneg hu.1.le _))
  have hb : Wall.spinFee G.V.P G.probe * u ≤ R*u^(G.V.σ/2) := by
    have hi : 1 ≤ b^(-(5:ℝ)) := one_le_rpow_of_pos_of_le_one_of_nonpos hp h.inside (by norm_num)
    refine mul_le_mul (hk.bare.trans (le_mul_of_one_le_right hK.le hi)) ?_ hu.1.le hR
    exact self_le_rpow_of_le_one hu.1.le hu.2 (by linarith only [ho])
  have hv := Source.Cloud.cov_error (h.pairing hf.source) hl hm hz ((h.point_error hf).mono hb)
  rw [Real.dist_eq] at hv
  let V := u^(G.V.σ/2)
  have hh : 0 ≤ V := rpow_nonneg hu.1.le _
  change |reading F w a x f - probe F a x u f| ≤
    G.V.N*(R*V)*R + G.V.N*(R*V+R)*(R*V) at hv
  refine hv.trans ?_
  have hz' := mul_le_of_le_one_right hR hr
  refine (add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hk.pair (by positivity : 0 ≤ R*V)) hR)
    (mul_le_mul_of_nonneg_right (mul_le_mul hk.pair (add_le_add hz' (le_refl R))
      (by positivity) hK.le) (by positivity : 0 ≤ R*V))).trans_eq ?_
  rw [show -(10:ℝ) = -(5:ℝ)+ -(5:ℝ) by norm_num,rpow_add hp]
  unfold R V
  ring

theorem series (hs : Segment F f g G.B M) (hm : 0 < M) :
    Series (8*K^2*u^(-(8:ℝ))) (fun t =>
      probe F a x u (affine f g (t/2)) * (F.mass (affine f g (t/2))/M)^2) := by
  have hd : 20*d ≤ dist (F.position 0) (F.position (siteAt F x)) := by
    rw [Frame.position_zero,dist_zero_left]
    linarith only [h.gap,h.le,h.pos]
  have hi := h.leftLeg.series (h.rightLeg hk) hs hd
  refine ((hi.scale (M^2)⁻¹).mono ?_).congr (fun t _ => ?_)
  · rw [abs_of_pos (by positivity : 0 < (M^2)⁻¹),inv_mul_eq_div,div_le_iff₀ (by positivity)]
    have hp := h.range.1
    have hu := hk.pos
    convert! mul_le_mul_of_nonneg_right hk.radius
      (by positivity : 0 ≤ 8*K*u^(-(8:ℝ))*M^2) using 1 <;>
      rw [show -(8:ℝ) = -(7:ℝ) + -(1:ℝ) by norm_num,rpow_add hp] <;> field_simp
  rw [Source.Expansion.measured,probe,div_pow,div_eq_inv_mul]
  ring

end Aperture

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central
end
