module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Calibration.Far
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Give both spatial bounds with the same amplitude coefficient. -/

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

def cost (β : ℝ) := max (tariff β*(8*reach)^(5/2:ℝ)) (capacity*4^(5/2:ℝ))

theorem cost_ge (hb : 0 < β) : tariff β ≤ cost β :=
  (le_mul_of_one_le_right (tariff_nonneg hb)
    (one_le_rpow (by linarith only [reach_one] : 1 ≤ 8*reach) (by norm_num : (0:ℝ) ≤ 5/2))).trans
    (le_max_left ..)

theorem cost_nonneg (hb : 0 < β) : 0 ≤ cost β := (tariff_nonneg hb).trans (cost_ge hb)

theorem depth_bound (h : Profile F w c x Y (K*depth c^(-3-β)) β)
    (hK : 0 ≤ K) (hj : ∀ z, |J z| ≤ 1) (i : Fin 3) :
    |∑ z ∈ box (F.extent w.L), record F w J Y i z| ≤ cost β*K*depth c^(-3-β) ∧
    |∑ z ∈ box (F.extent w.L), record F w J Y i z| ≤ cost β*K*depth x^(-(5/2:ℝ)) := by
  have hs := h.power
  have hc := depth_pos c
  have hh := depth_pos x
  have hp := reach_pos
  have ht := tariff_nonneg hs
  have h₁ := (total h hj i).trans_eq (mul_assoc ..).symm
  have h₂ : K*depth c^(-3-β) ≤ K :=
    mul_le_of_le_one_right hK (rpow_le_one_of_one_le_of_nonpos (depth_one _) (by linarith only [hs]))
  refine ⟨h₁.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (cost_ge hs) hK) (by positivity)),?_⟩
  rcases le_total (8*reach*depth c) (depth x) with hx|hx
  · exact (sensor_far h hj hx i).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (le_max_right ..) h₂ h.nonneg (cost_nonneg hs)) (by positivity))
  have hi := rpow_le_rpow_of_nonpos hh hx (by norm_num : -(5/2:ℝ) ≤ 0)
  have hu : depth c^(-3-β) ≤ (8*reach)^(5/2:ℝ)*depth x^(-(5/2:ℝ)) := by
    refine (rpow_le_rpow_of_exponent_le (depth_one _) (show -3-β ≤ -(5/2:ℝ)
      by linarith only [hs])).trans (le_trans (le_of_eq ?_)
        (mul_le_mul_of_nonneg_left hi (by positivity)))
    rw [mul_rpow (by positivity) hc.le,← mul_assoc,← rpow_add (by positivity),
      add_neg_cancel,rpow_zero,one_mul]
  refine h₁.trans ((mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ tariff β*K)).trans ?_)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left ..) hK) (by positivity))
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Calibration
end
