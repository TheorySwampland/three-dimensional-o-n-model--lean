module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Calibration.Inner
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A small loss in the height and the source depth absorbs the full short-range budget. -/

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
open Equator.Quiet.Profile (Count)
open Equator.Quiet.Profile.Insertion (cut dyadicCost dyadicCost_ge)
open Source.Insertion (drift coefficient)
open Source.Distant (proximity proximity_price capacity capacity_pos bulk bulk_pos ball_price exterior_sum)
open scoped Classical
variable {ρ β η γ E P Z : ℝ} {x y : Point 2} {i : Fin 3} {J : Site → ℝ}
    {Y : Site → ℝ} {s : Finset Site}
open Moment.Trial (Budget Length SourceData schedule stage hole source_zero coupled regular)
open Source.Expansion (affine)
variable {j : Site}
variable {R₀ C₀ : ℝ}
variable (h : Entry F S w M a q p D l m e K β ρ L c x ω g)

def innerCost (S : Shell ν B G) (K D b : ℝ) :=
  2*D*Chart.plain K*8^3*inflation*joint S*b^30

theorem innerCost_nonneg (S : Shell ν B G) (hK : 1 ≤ K) (hD : 1 ≤ D) :
    0 ≤ innerCost S K D b := by
  have := Chart.plain_pos hK
  have := inflation_pos
  have := joint_pos S
  have := zero_lt_one.trans_le hD
  unfold innerCost
  positivity

theorem short_scale (S : Shell ν B G) (hk : 1 ≤ K) (hL : 1 ≤ L)
    (hr : ρ ∈ Ioc (0:ℝ) 1) (hp : p ≤ 1/10000) (hD : 1 ≤ D) (hd : 1 ≤ d)
    (hb : β ≤ 1/100) (hE : 6 ≤ E) :
    2*D*amplitude K ρ L*inflation*joint S*(span b ρ p d)^30*d^(-(17/4:ℝ)) ≤
      innerCost S K D b * ρ^(11/5:ℝ)*L^E*d^(-3-β) := by
  have hs := innerCost_nonneg (b := b) S hk hD
  have hy := zero_lt_one.trans_le hd
  have hl := zero_lt_one.trans_le hL
  have hρ := hr.1
  have he : ρ^(9/4:ℝ)*(ρ^(-2*p))^30 ≤ ρ^(11/5:ℝ) := by
    rw [← rpow_natCast (ρ^(-2*p)),← rpow_mul hρ.le,← rpow_add hρ]
    exact rpow_le_rpow_of_exponent_ge hρ hr.2 (by push_cast; linarith only [hp])
  have ht : (d^(1/1000:ℝ))^30*d^(-(17/4:ℝ)) ≤ d^(-3-β) := by
    rw [← rpow_natCast (d^(1/1000:ℝ)),← rpow_mul hy.le,← rpow_add hy]
    exact rpow_le_rpow_of_exponent_le hd (by push_cast; linarith only [hb])
  have hu : L^6 ≤ L^E := by
    rw [← rpow_natCast]; exact rpow_le_rpow_of_exponent_le hL (by push_cast; exact hE)
  refine le_trans (le_of_eq ?_) (mul_le_mul
    (mul_le_mul (mul_le_mul_of_nonneg_left he hs) hu (by positivity) (by positivity))
    ht (by positivity) (by positivity))
  unfold innerCost amplitude span
  ring

include h
theorem Entry.short_rate (hb : exp 2 ≤ b) (hr : reach ≤ b)
    (hu : ∀ R ≥ b, Budget S D (Chart.price K) R) (hE : 6 ≤ E)
    (hz : w.a ≤ ‖F.position z‖) (hv : ‖F.position z‖ ≤ 4*w.L)
    (he : ‖F.position z‖ ≤ reach) :
    |delta F w a (value F w ω) ω g z| ≤
      (innerCost S K D b * ρ^(11/5:ℝ)*L^E*depth c^(-3-β))*(inner F z)^(-(31/8:ℝ)) :=
  (h.inner_value hb hr hu hz hv he).trans
    (mul_le_mul_of_nonneg_right (short_scale S h.law.price.1 h.limits.size h.limits.unit
      h.budget.2 h.packet.budget (depth_one c) h.rate.2 hE)
      (rpow_nonneg (le_min zero_le_one (norm_nonneg _)) _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Calibration
end
