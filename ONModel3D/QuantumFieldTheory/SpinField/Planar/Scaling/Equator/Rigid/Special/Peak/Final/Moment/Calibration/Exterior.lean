module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Calibration.Ball
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Sum the outer part using the actual two centers at the same time. -/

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

theorem proximity_one {y : Point 2} (h : reach ≤ ‖y‖) (c : Point 2) :
    1 ≤ min ‖y‖ (1+dist y c) :=
  le_min (reach_one.trans h) (le_add_of_nonneg_right dist_nonneg)

theorem remote_record (h : Profile F w c x Y K β) (hj : ∀ z, |J z| ≤ 1)
    (i : Fin 3) (hz : reach ≤ ‖F.position z‖) :
    |record F w J Y i z| ≤ K*bulk F*(proximity F c z)^(-3-β) := by
  have hu := bulk_pos F
  have hp := zero_lt_one.trans_le (proximity_one hz c)
  have ht := h.nonneg
  rw [record,abs_mul]
  by_cases he : coefficient F w.a w.L i z = 0
  · rw [he,mul_zero,abs_zero,zero_mul]
    exact mul_nonneg (mul_nonneg ht hu.le) (rpow_nonneg hp.le _)
  have hx : Trim.useAt F w i (-1) ‖F.position z‖ z :=
    ⟨he,by linarith only [norm_nonneg (F.position z)],le_rfl⟩
  refine (mul_le_mul_of_nonneg_right (Trim.weight_le hx (hj z)) (abs_nonneg _)).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (h.remote z hz (active h.lower h.upper he).2.le) hu.le).trans_eq
    (by unfold bulk; ring)

def tariff (β : ℝ) := innerFee + 2*capacity*8*dyadicCost β

theorem tariff_nonneg (h : 0 < β) : 0 ≤ tariff β :=
  add_nonneg innerFee_nonneg (mul_nonneg (by have := capacity_pos; positivity)
    (zero_le_one.trans (dyadicCost_ge h)))

theorem total (h : Profile F w c x Y K β) (hj : ∀ z, |J z| ≤ 1) (i : Fin 3) :
    |∑ z ∈ box (F.extent w.L), record F w J Y i z| ≤ tariff β*K := by
  rw [split]
  refine (abs_add_le ..).trans (le_trans (b := innerFee*K + K*(2*capacity)*8*dyadicCost β*(1:ℝ)^(-β)) (add_le_add (local_sum h hj i) ?_) (le_of_eq ?_))
  · exact exterior_sum (proximity_price h.positive c)
      (mul_nonneg zero_le_two capacity_pos.le) h.nonneg h.power
      (fun z hz => remote_record h hj i (Finset.mem_filter.mp hz).2.le) (le_refl 1)
      (fun z hz => proximity_one (Finset.mem_filter.mp hz).2.le c)
  rw [one_rpow,tariff]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Calibration
end
