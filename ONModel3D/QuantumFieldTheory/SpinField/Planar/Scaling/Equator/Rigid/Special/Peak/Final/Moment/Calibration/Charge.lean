module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Calibration.Coverage
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Use one constant for the source-centered estimate and the remote-sensor estimate. -/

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

def payment (S : Shell ν B G) (K U D C β b : ℝ) :=
  max 1 (cost β * allowance S K U D C β b)

include h

theorem Entry.charge (hb : exp 2 ≤ b) (hr : reach ≤ b)
    (ht : ∀ R ≥ b, Budget S D (Chart.price K) R)
    (hu : 1 ≤ U) (hc : 1 ≤ C)
    (hv : Readout F w a (value F w ω) ω c (U*Chart.expense K L^C) β)
    (hj : ∀ z, |J z| ≤ 1) (i : Fin 3) :
    let P := payment S K U D C β b
    let y := endpoint F w a (value F w ω) ω g J i
    |y| ≤ P * ρ^(11/5:ℝ) * L^(degree C) * depth c^(-3-β) ∧
    |y| ≤ P * ρ^(11/5:ℝ) * (L*depth c)^(degree C) * depth x^(-(5/2:ℝ)) := by
  intro P y
  have hL := h.limits.size
  have h₀ := zero_lt_one.trans_le hL
  have hρ := h.limits.unit.1
  have hd := depth_pos c
  have hx := depth_pos x
  have ha := allowance_nonneg S h.law.price.1 hu h.packet.budget C β b
  have hp := h.profile hb hr ht hu hc hv
  obtain ⟨h₁,h₂⟩ := depth_bound hp (by positivity) hj i
  have he : cost β * (allowance S K U D C β b * ρ^(11/5:ℝ) * L^(degree C)) ≤
      P * ρ^(11/5:ℝ) * L^(degree C) := by
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..)
      (by positivity)) (by positivity)
  have hv' : 1 ≤ P := le_max_left ..
  have hm := zero_lt_one.trans_le hv'
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right he (by positivity)),
    h₂.trans (mul_le_mul_of_nonneg_right (he.trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow h₀.le (le_mul_of_one_le_right h₀.le (depth_one c))
        (le_trans (by norm_num) (degree_ge hc))) (by positivity))) (by positivity))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Calibration
end
