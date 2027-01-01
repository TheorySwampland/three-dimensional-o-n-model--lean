module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Calibration.Data
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A small power of the source depth suffices for all short-window corrections. -/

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

def span (b ρ p d : ℝ) := b*ρ^(-2*p)*d^(1/1000:ℝ)

theorem span_le (hb : 1 ≤ b) (hp : 0 < p) (hr : ρ ∈ Ioc (0:ℝ) 1) (hd : 1 ≤ d) :
    b ≤ span b ρ p d := by
  have hx := rpow_le_rpow_of_exponent_ge hr.1 hr.2 (show -2*p ≤ 0 by linarith only [hp])
  rw [rpow_zero] at hx
  unfold span
  rw [mul_assoc]
  exact le_mul_of_one_le_right (zero_le_one.trans hb)
    (one_le_mul_of_one_le_of_one_le hx (one_le_rpow hd (by norm_num)))

theorem length_power (s : Shape 1 ρ L c ω) (d : Range 1 ρ L c x m)
    (hp : p ∈ Ioc (0:ℝ) (1/10000)) (hb : exp 2 ≤ b)
    (hx : X = span b ρ p (depth c)) (hy : ‖y‖ ≤ X) :
    exp (2*p*|ω y|) ≤ X^12 := by
  have h₂ : 2 ≤ b := le_trans (by linarith only [add_one_le_exp (2:ℝ)]) hb
  have hu : 2 ≤ X := h₂.trans (hx.symm ▸ span_le (by linarith only [h₂]) hp.1 d.unit (depth_one c))
  have hr : 0 < X := by linarith only [hu]
  have he := Chart.calibrated s d ⟨hp.1,hp.2.trans (by norm_num)⟩
    (show 4*p ≤ (2/1000)/2 by linarith only [hp.2]) y
  rw [show (2/1000:ℝ)/2=1/1000 by norm_num] at he
  have hρ := d.unit.1
  have h₁ := depth_one c
  have h₃ : depth (y-c) ≤ 2*X*depth c := by
    have h₄ : depth (y-c) ≤ X+depth c := by
      unfold depth
      linarith only [hy,norm_sub_le y c]
    exact h₄.trans (by nlinarith only [h₁,hu])
  have hd := depth_pos c
  refine he.trans ((mul_le_mul (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ ρ^(-2*p)))
    (rpow_le_rpow (depth_pos _).le h₃ (by norm_num : (0:ℝ) ≤ 1/1000)) (rpow_nonneg (depth_pos _).le _)
    (by have := exp_pos (2:ℝ); have := this.trans_le hb; positivity)).trans ?_)
  rw [mul_rpow (by positivity) hd.le,mul_comm ((2*X)^(1/1000:ℝ))]
  have h₅ : (2*X)^(1/1000:ℝ) ≤ 2*X :=
    rpow_le_self_of_one_le (by linarith only [hu]) (by norm_num)
  have heq : b * ρ^(-2*p) * depth c^(1/1000:ℝ) = X := hx.symm
  rw [← mul_assoc,heq]
  refine (mul_le_mul_of_nonneg_left h₅ hr.le).trans ?_
  exact (show X*(2*X) ≤ X^3 by nlinarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg X)]).trans (pow_le_pow_right₀ (by linarith only [hu]) (by norm_num))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Calibration
end
