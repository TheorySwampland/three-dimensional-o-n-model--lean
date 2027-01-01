module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Calibration.Powers
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Calibration.Absorb
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Calibration.Volume
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Combine the estimates from the core and the exterior before summation. -/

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

def allowance (S : Shell ν B G) (K U D C β b : ℝ) :=
  innerCost S K D b + outerCost K U D C β

theorem allowance_nonneg (S : Shell ν B G) (hK : 1 ≤ K) (hu : 1 ≤ U) (hD : 1 ≤ D)
    (C β b : ℝ) : 0 ≤ allowance S K U D C β b :=
  add_nonneg (innerCost_nonneg S hK hD) (outerCost_nonneg hK hu D C β)

include h

theorem Entry.profile (hb : exp 2 ≤ b) (hr : reach ≤ b)
    (ht : ∀ R ≥ b, Budget S D (Chart.price K) R)
    (hu : 1 ≤ U) (hc : 1 ≤ C)
    (hv : Readout F w a (value F w ω) ω c (U*Chart.expense K L^C) β) :
    Profile F w c x (delta F w a (value F w ω) ω g)
      (allowance S K U D C β b * ρ^(11/5:ℝ)*L^(degree C)*depth c^(-3-β)) β := by
  have hK := h.law.price.1
  have hD := h.packet.budget
  have hρ := h.limits.unit.1
  have hL := h.limits.size
  have h₀ := zero_lt_one.trans_le hL
  have hd := depth_pos c
  have hs := allowance_nonneg S hK hu hD C β b
  have ha {X : ℝ} (hX : X ≤ allowance S K U D C β b) :
      X*ρ^(11/5:ℝ)*L^(degree C)*depth c^(-3-β) ≤
        allowance S K U D C β b * ρ^(11/5:ℝ)*L^(degree C)*depth c^(-3-β) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hX (by positivity)) (by positivity)) (by positivity)
  refine ⟨h.radius,h.limit,Near.depth_scale h.packet,h.packet.depth.trans h.packet.time,
    by positivity,h.rate.1,?_,?_,fun _ => delta_localized h.test⟩
  · intro z hz hw he
    exact (h.short_rate hb hr ht (degree_ge hc) hz hw he).trans
      (mul_le_mul_of_nonneg_right (ha (le_add_of_nonneg_right (outerCost_nonneg hK hu D C β)))
        (rpow_nonneg (le_min zero_le_one (norm_nonneg _)) _))
  intro z hz hw
  have hp : 1 ≤ proximity F c z := proximity_one hz c
  have he := zero_lt_one.trans_le (Chart.expense_one hK hL)
  have hu' := zero_lt_one.trans_le hu
  exact (h.remote_value hv (by positivity) hz hw).trans
    ((outer_scale hK hu hL h.limits.unit h.budget.2 (depth_one c) hp C β).trans
      (mul_le_mul_of_nonneg_right (ha (le_add_of_nonneg_left (innerCost_nonneg S hK hD)))
        (rpow_nonneg (zero_le_one.trans hp) _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Calibration
end
