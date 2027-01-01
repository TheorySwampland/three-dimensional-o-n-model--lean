module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Calibration.Weak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The point price is independent of the length counterterm. Only the scalar leg needs the length factor, and its distant mask is read at the smaller radius. -/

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

variable (h : Fee.Stage F S w M a q p D l b U δ) (hf : PositiveSource f B)
    (hh : 1 ≤ H) (hc : |F.correction 1 z ω| ≤ H*a) (hv : v ∈ Icc l w.u)

include h hf

theorem point (hk : 10^10 ≤ k) :
    Paid (F.region 0 (k/10^7)) (F.site f) (F.point 0) (Fee.point S b) := by
  have hl := h.aperture.trans (h.inner.trans h.small_sensor)
  have hd := h.fixed.ready.extend (hl.trans h.fixed.margin)
    (by linarith only [h.opening.inner])
  have he := hd.paid_magnetic hf 0
  rw [Frame.position_zero] at he
  exact he.extend (F.region_mono _ (by linarith only [hk,h.opening.inner]))

include hh hc hv

theorem wide (hr : 10^10 ≤ r) (hw : r ≤ 8*w.L) (hg : G.cost*10^33 ≤ r^δ)
    (hd : Fee.Dose F f z r d S.σ) :
    Paid (F.region z (r/10^7)) (F.site f) (leg F a v z f ω)
      ((totalCost S b U δ + S.P.A)*H*r^(-3+2*δ)) := by
  have h₁ := Fee.restore_charge h.slice.size (Moment.charge h.cap h.toPacket h.control h.unit
    h.opening h.enough h.small_sensor h.margin le_rfl h.rate le_rfl hr hw hd.interval
    hd.volume hf hd.field hd.slope hh hc hv)
  have h₂ := h.paid (by linarith only [hr]) hw hg hf z
  have ht : 0 ≤ totalCost S b U δ := by unfold totalCost; positivity
  have hs := S.P.wall.pos
  have hp := zero_lt_one.trans_le hh
  have hm : 1 ≤ r := by linarith only [hr]
  have hr' := zero_lt_one.trans_le hm
  have hl : d ≤ r^(-(3:ℝ)) := by
    rw [rpow_neg hr'.le,show r^(3:ℝ) = r^3 by norm_num,← one_div,le_div_iff₀ (by positivity)]
    exact hd.volume
  refine (h₁.apply h₂).mono ?_
  rw [add_mul,add_mul]
  refine add_le_add ?_ ?_
  · rw [rpow_add hr']
    rw [mul_assoc (totalCost S b U δ*H)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hl
      (rpow_le_rpow_of_exponent_le hm (by linarith only [h.margin.1]))
      (by positivity) (by positivity)) (by positivity)
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hs.le hh) (by positivity)

theorem narrow (hz : 10^10 ≤ k) (hd : Decay S.σ A c f) (ha : 1 ≤ A)
    (ht : Fee.bound S b A ≤ T*A) :
    Paid (F.region z (k/10^7)) (F.site f) (leg F a v z f ω) (T*A*H) := by
  have hs := h.fixed.price hf ⟨hv.1,hv.2.trans h.small_sensor⟩ (zero_le_one.trans ha)
    (regular hd ha h.opening.small _) hh hc false
  exact (hs.extend (F.region_mono _ (by linarith only [hz]))).mono
    (mul_le_mul_of_nonneg_right ht (zero_le_one.trans hh))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Calibration
end
