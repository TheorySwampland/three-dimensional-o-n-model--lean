module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Calibration.Remote
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Separate the window size, height, and physical distance exponents before choosing the large-window thresholds. -/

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

def area (K : ℝ) := Chart.expense K 1

theorem area_one (hK : 1 ≤ K) : 1 ≤ area K := Chart.expense_one hK le_rfl

def outerCost (K U D C β : ℝ) :=
  4 * (Chart.plain K*8^3) * (U*area K^C) * (D*exp 2)^2 * (2:ℝ)^β

theorem outerCost_nonneg (hK : 1 ≤ K) (hu : 1 ≤ U) (D C β : ℝ) :
    0 ≤ outerCost K U D C β := by
  have := Chart.plain_pos hK
  have := zero_lt_one.trans_le hu
  have := zero_lt_one.trans_le (area_one hK)
  unfold outerCost
  positivity

def degree (C : ℝ) := 6+6*C

theorem degree_ge (hc : 1 ≤ C) : 6 ≤ degree C := by unfold degree; linarith only [hc]

theorem spatial (hd : 1 ≤ d) (hr : 1 ≤ R) (β : ℝ) :
    ((2*d*R)^(β/2))^2*d^(-3-2*β)*R^(-3-2*β) =
      (2:ℝ)^β*d^(-3-β)*R^(-3-β) := by
  have hp := zero_lt_one.trans_le hd
  have hq := zero_lt_one.trans_le hr
  rw [← rpow_natCast,← rpow_mul (by positivity),show β/2*((2:ℕ):ℝ) = β by push_cast;ring,
    mul_rpow (by positivity) hq.le,mul_rpow (by norm_num) hp.le]
  have he {x : ℝ} (h : 0 < x) : x^(-3-β) = x^β*x^(-3-2*β) := by
    rw [← rpow_add h]; congr 1; ring
  rw [he hp,he hq]
  ring

theorem width (hK : 1 ≤ K) (hL : 1 ≤ L) (C : ℝ) :
    Chart.expense K L ^ C = area K ^ C * L^(6*C) := by
  have hk := zero_lt_one.trans_le (area_one hK)
  have hl := zero_lt_one.trans_le hL
  have he : Chart.expense K L = area K * L^6 := by unfold area Chart.expense; ring
  rw [he,mul_rpow hk.le (by positivity),← rpow_natCast,← rpow_mul hl.le]
  norm_num

theorem outer_scale (hK : 1 ≤ K) (hu : 1 ≤ U) (hL : 1 ≤ L)
    (hr : ρ ∈ Ioc (0:ℝ) 1) (hp : p ≤ 1/10000)
    (hd : 1 ≤ d) (hR : 1 ≤ R) (C β : ℝ) :
    4*amplitude K ρ L*(U*Chart.expense K L^C)*(lever D ρ p β d R)^2*
      d^(-3-2*β)*R^(-3-2*β) ≤
    (outerCost K U D C β * ρ^(11/5:ℝ)*L^(degree C)*d^(-3-β))*R^(-3-β) := by
  have hx := hr.1
  have hy := zero_lt_one.trans_le hd
  have hz := zero_lt_one.trans_le hR
  have hl := zero_lt_one.trans_le hL
  have hh := outerCost_nonneg hK hu D C β
  have he : ρ^(9/4:ℝ)*(ρ^(-2*p))^2 ≤ ρ^(11/5:ℝ) := by
    rw [← rpow_natCast (ρ^(-2*p)),← rpow_mul hx.le,← rpow_add hx]
    exact rpow_le_rpow_of_exponent_ge hx hr.2 (by push_cast;linarith only [hp])
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he hh) (by positivity)) (by positivity)) (by positivity))
  rw [width hK hL,degree,rpow_add hl,show L^(6:ℝ) = L^6 by norm_num]
  unfold amplitude lever Chart.ceiling outerCost
  linear_combination 4 * (Chart.plain K*8^3)*(U*area K^C)*(D*exp 2)^2*(ρ^(9/4:ℝ)*(ρ^(-2*p))^2)*(L^6*L^(6*C)) * spatial hd hR β

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Calibration
end
