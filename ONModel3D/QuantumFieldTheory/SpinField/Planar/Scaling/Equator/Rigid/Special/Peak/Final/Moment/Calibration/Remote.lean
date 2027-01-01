module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Calibration.Outer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Apply the two asymmetric covariance bounds with the source amplitude still attached. -/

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

def Readout (F : Frame) (w : Window) (a : ℝ) (f ω : Point 2 → ℝ)
    (c : Point 2) (U β : ℝ) :=
  ∀ z, ‖F.position z‖ ∈ Icc reach (4*w.L) →
    ∀ H ≥ (1:ℝ), |F.correction 1 0 ω| ≤ H*a → |F.correction 1 z ω| ≤ H*a →
    let k := ‖F.position z‖
    let d := depth (F.position z-c)
    k*(depth c)^(-(17/4:ℝ))*|cov F f (F.point 0) (leg F a w.v z f ω)| ≤
      U*H*price (depth c) d k (2*β) ∧
    k*d^(-(17/4:ℝ))*|cov F f (leg F a w.u 0 f ω) (F.point (F.position z))| ≤
      U*H*price (depth c) d k (2*β)

theorem scale_term {y v : ℝ} (hk : 0 ≤ k) (hR : 0 ≤ R)
    (hu : |y| ≤ R*X) (hv : k*X*|v| ≤ V) :
    k*|y*v| ≤ R*V := by
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu (abs_nonneg _)) hk).trans ?_
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hv hR)

theorem price_proximity (hβ : 0 < β) (h : reach ≤ ‖F.position z‖) (c : Point 2) :
    price (depth c) (depth (F.position z-c)) ‖F.position z‖ (2*β) ≤
      (depth c)^(-3-2*β)*(2*(proximity F c z)^(-3-2*β)) := by
  have hp := zero_lt_one.trans_le (proximity_one h c)
  rw [price,two_mul ((proximity F c z)^(-3-2*β))]
  refine mul_le_mul_of_nonneg_left
    (add_le_add (rpow_le_rpow_of_nonpos hp ?_ (by linarith only [hβ]))
      (rpow_le_rpow_of_nonpos hp (min_le_left ..) (by linarith only [hβ])))
    (rpow_nonneg (depth_pos _).le _)
  rw [depth,← dist_eq_norm]
  exact min_le_right ..

include h

theorem Entry.remote_value (hv : Readout F w a (value F w ω) ω c U β) (hU : 0 ≤ U)
    (hz : reach ≤ ‖F.position z‖) (ht : ‖F.position z‖ ≤ 4*w.L) :
    ‖F.position z‖*|delta F w a (value F w ω) ω g z| ≤
      4*amplitude K ρ L*U*(lever D ρ p β (depth c) (proximity F c z))^2*
        depth c^(-3-2*β)*proximity F c z^(-3-2*β) := by
  obtain ⟨hr,h₀,hm⟩ := h.lever_bound hz ht 0 (by simp)
  obtain ⟨_,h₁,hn⟩ := h.lever_bound hz ht z (by simp)
  obtain ⟨hy,hx⟩ := hv z ⟨hz,ht⟩ _ hr h₀ h₁
  rw [Frame.position_zero,zero_sub,show depth (-c) = depth c by rw [depth,depth,norm_neg]] at hm
  have hp := zero_lt_one.trans_le hr
  have ha := amplitude_pos h.law.price.1 h.limits.unit.1 h.limits.size
  have e₀ := scale_term (norm_nonneg _) (mul_pos hp ha).le hm hy
  have e₁ := scale_term (norm_nonneg _) (mul_pos hp ha).le hn hx
  unfold delta
  refine (mul_le_mul_of_nonneg_left (abs_add_le ..) (norm_nonneg _)).trans ?_
  rw [mul_add]
  refine (add_le_add e₀ e₁).trans ?_
  have hl := mul_le_mul_of_nonneg_left (price_proximity h.rate.1 hz c)
    (by positivity : 0 ≤ U*lever D ρ p β (depth c) (proximity F c z))
  rw [← two_mul,← mul_assoc]
  exact (mul_le_mul_of_nonneg_left hl (by positivity :
    0 ≤ 2*(lever D ρ p β (depth c) (proximity F c z)*amplitude K ρ L))).trans_eq
      (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Calibration
end
