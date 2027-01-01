module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Central.Tariff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Choose the wall as a fixed fraction of the smaller of the observation
distance and one. Its relative size is uniform even for a moving inner cutoff. -/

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

open Equator.Quiet.Profile.Insertion (cut_smooth cut_compact)
variable {W y : ℝ} {p₀ : Point 2}
variable {β : ℝ}

def wall (x : Point 2) := min ‖x‖ 1 / 10^9

def inside (G : Rig ν) (x : Point 2) := wall x / G.V.T.margin

theorem unit (G : Rig ν) : 0 < G.V.T.margin := by linarith only [G.V.T.margin_ge]

theorem walls (hk : Tariff G K) (hx : exp (-(9/10*M)) ≤ ‖x‖)
    (hm : 0 ≤ M) (hl : 10^9*K ≤ exp M) :
    exp (-(2*M)) ≤ inside G x := by
  have hp := unit G
  have ho : exp (-M) ≤ min ‖x‖ 1 := le_min
    ((exp_le_exp.mpr (by linarith only [hm])).trans hx)
    (exp_le_one_iff.mpr (neg_nonpos.mpr hm))
  have ht : 10^9*G.V.T.margin ≤ exp M :=
    (mul_le_mul_of_nonneg_left hk.margin (by norm_num)).trans hl
  rw [inside,wall,le_div_iff₀ hp,le_div_iff₀ (by norm_num : (0:ℝ) < 10^9)]
  exact le_trans (le_of_eq (by ring))
    ((mul_le_mul_of_nonneg_left ht (exp_pos (-(2*M))).le).trans
      (by rw [← exp_add,show -(2*M)+M = -M by ring]; exact ho))

theorem Ready.pair {G : Rig F.ν} (h : Ready F w G a q t) (hb : w.u ≤ inside G x) :
    Pair F w G a q t (inside G x) (wall x) x := by
  have hp := h.prepared.positive.trans_le (h.inner.trans hb)
  have he : G.V.T.margin*inside G x = wall x := mul_div_cancel₀ _ (unit G).ne'
  have hd : inside G x ≤ wall x := by linarith only [G.V.T.margin_mul hp.le,hp,he]
  have h₀ : 10^9*wall x ≤ ‖x‖ := by
    rw [wall,mul_div_cancel₀ _ (by norm_num : (10:ℝ)^9 ≠ 0)]
    exact min_le_left ..
  have h₁ : 10^9*wall x ≤ 1 := by
    rw [wall,mul_div_cancel₀ _ (by norm_num : (10:ℝ)^9 ≠ 0)]
    exact min_le_right ..
  refine ⟨h,he,?_,?_,?_,?_⟩
  · linarith only [hp,hd,h₁]
  · exact hb
  · linarith only [hp,hd,hb,h.inner,h.prepared.room,h.prepared.radius,h₀,h.offset x,
      norm_le_norm_sub_add x (F.position (siteAt F x))]
  linarith only [h₀,hb,hd,hp]

theorem relative (hk : Tariff G K) (hx : 0 < ‖x‖) (hl : 1 ≤ L) (he : ‖x‖ ≤ L) :
    inside G x ^ (-(4:ℝ)) ≤ (10^9*K)^4 * L^4 * ‖x‖^(-(4:ℝ)) := by
  have hp := unit G
  have hK := hk.pos
  have hL := zero_lt_one.trans_le hl
  have hu := lt_min hx one_pos
  have hb : 0 < inside G x := by unfold inside wall; positivity
  have hi : ‖x‖ ≤ L*min ‖x‖ 1 := by
    rw [mul_min_of_nonneg _ _ hL.le,mul_one]
    exact le_min (le_mul_of_one_le_left hx.le hl) he
  have hd : (inside G x)⁻¹ ≤ 10^9*K*L*‖x‖⁻¹ := by
    rw [inside,wall,inv_div,div_div_eq_mul_div,← div_eq_mul_inv,
      div_le_div_iff₀ hu hx]
    have hj := mul_le_mul hk.margin hi hx.le hK.le
    linarith only [hj]
  rw [rpow_neg hb.le,rpow_neg hx.le,show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,
    rpow_natCast,rpow_natCast,← inv_pow,← inv_pow,← mul_pow,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hd _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central
end
