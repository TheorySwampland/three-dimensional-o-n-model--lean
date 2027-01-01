module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Calibration.Cap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Integrate the singularity in the core using an eighth power of the annulus radius. -/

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

def innerFee :=
  2*Count.volumeCost*reach^(31/8:ℝ)*dyadicCost (1/8)*reach^(1/8:ℝ)

theorem innerFee_nonneg : 0 ≤ innerFee := by
  have := Count.volumeCost_pos
  have := reach_pos
  have := zero_le_one.trans (dyadicCost_ge (by norm_num : 0 < (1/8:ℝ)))
  unfold innerFee
  positivity

theorem close_abs (h : Profile F w c x Y K β) (hj : ∀ z, |J z| ≤ 1) (i : Fin 3)
    (hr : 0 < r) (hu : r ≤ reach) (hz : ‖F.position z‖ ∈ Icc r (2*r)) :
    |sensorCut F w i J Y z| ≤ K*(r/reach)^(-(31/8:ℝ)) ∨ reach < ‖F.position z‖ := by
  rcases le_or_gt ‖F.position z‖ reach with hv|hv
  · left
    have hp := reach_pos
    have ht := h.nonneg
    rw [sensorCut]
    split
    · rw [abs_zero]; positivity
    rename_i he
    have he' := active h.lower h.upper he
    have hb : r/reach ≤ inner F z :=
      le_min ((div_le_one hp).mpr hu) ((div_le_self hr.le reach_one).trans hz.1)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hj z)).trans
      ((h.nearby z he'.1.le he'.2.le hv).trans
        (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (div_pos hr hp) hb (by norm_num)) ht))
  exact Or.inr hv

theorem local_sum (h : Profile F w c x Y K β) (hj : ∀ z, |J z| ≤ 1) (i : Fin 3) :
    |∑ z ∈ box (F.extent w.L), F.ringMoment (Near.cap F w reach (fun _ => 1)) i z *
      sensorCut F w i J Y z| ≤ innerFee*K := by
  have hp := reach_pos
  have ht := h.nonneg
  have hv := Count.volumeCost_pos
  rcases le_total w.a reach with ha|ha
  · let G := fun z => if ‖F.position z‖ ≤ reach then sensorCut F w i J Y z else 0
    have he : (∑ z ∈ box (F.extent w.L), F.ringMoment (Near.cap F w reach (fun _ => 1)) i z *
      sensorCut F w i J Y z) = ∑ z ∈ box (F.extent w.L),
        F.ringMoment (Near.cap F w reach (fun _ => 1)) i z * G z := by
      refine Finset.sum_congr rfl fun z _ => ?_
      unfold G
      split
      · rfl
      rename_i hz
      rw [Near.ring,ite_eq_right hz,zero_mul,zero_mul,zero_mul]
    rw [he]
    refine le_trans ((cap (F := F) h.lower h.upper).series h.lower ha h.mesh
      (by positivity : 0 ≤ 2*Count.volumeCost*(K*reach^(31/8:ℝ)))
      (by norm_num : 0 < (1/8:ℝ)) i ?_) (le_of_eq (by unfold innerFee; ring))
    intro r hr W hW
    have hy := h.lower.trans_le hr.1
    have hu := h.mesh.trans (mul_le_mul_of_nonneg_right hr.1 (exp_pos _).le)
    refine (Near.absolute hW hy hu (by positivity : 0 ≤ K*(r/reach)^(-(31/8:ℝ)))
      (X := G) ?_ i).trans_eq ?_
    · intro z hz
      unfold G
      split
      · rename_i hl
        exact (close_abs h hj i hy hr.2 hz).resolve_right (not_lt.mpr hl)
      rw [abs_zero]; positivity
    rw [div_rpow hy.le hp.le,rpow_neg hp.le,div_inv_eq_mul,← rpow_natCast]
    have hx : r^((4:ℕ):ℝ)*r^(-(31/8:ℝ)) = r^(1/8:ℝ) := by rw [← rpow_add hy]; norm_num
    rw [← hx]
    ring
  simp only [Frame.ringMoment,Near.cap_zero ha h.lower,zero_mul,Finset.sum_const_zero,abs_zero]
  exact mul_nonneg innerFee_nonneg ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Calibration
end
