module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Limit.Support
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The shrinking observations and any fixed smooth replacement have a uniformly small difference on the observation band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer

open Critical Reference MeasureTheory Filter Finset Network.Flow
open QFTInfra.Foundation (Point)
open Critical.Interaction (Kernel UnitTwoPoint radius)
open Network.Diagram (radius_triangle radius_distance_comm)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Strong.Magnetic (info info_le info_mono)
open Letter.Packet.Field.Annulus (band within beyond pair)
open Chain.Scale.Report.Gain.Joining
open Meet.Marker (Second word)
open Meet.Calibration (enlarge)
open Product (Markov Spot Squares)
open scoped Topology Classical

variable {μ : FieldLaw 2} {δ C L B σ ℓ t D K₁ c : ℝ} {K : Kernel 2} {G : Reference.Source}
    {A I : Type} [Fintype A] {V : Reader (A × Tag.Bits)}
    {i j : I} {S : Finset I} {ψ : RealTest} {Q : FieldLaw 2}
    {w : I → Mark.Leg} {M N : ℕ} {v : Mark.Leg}
    {H : Field 2 → ℝ} {Z : ℕ → Field 2 → ℝ}
local notation "P₀" => μ.toMeasure

theorem Sample.accurate (h : Sample μ V δ ℓ K ψ) (hc : 0 < c) (hr : ready c v M) :
    ∃ σ > (0:ℝ), ∃ e ≥ (0:ℝ), ∀ m n : ℕ, m ≤ n →
      Second μ.toMeasure (narrow μ V δ ℓ c v (M+n) -
        shadow μ (ordinaryAt ψ δ v (M+m)) v.1 (width c v))
          (e * (zoom m).val^σ) := by
  obtain ⟨σ,hσ,hσ',L,hL,ha⟩ := h.estimate
  obtain ⟨Q,hψ⟩ := h.probe
  obtain ⟨G,hg⟩ := h.source
  let C := max (1:ℝ) c⁻¹
  have hC : 1 ≤ C := le_max_left _ _
  have hC₀ := zero_lt_one.trans_le hC
  have hR := width_pos hc v
  have hw : v.2.1.val ≤ C * width c v := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hR.le)
    rw [width,inv_mul_cancel_left₀ hc.ne']
  refine ⟨σ,hσ,(C*L+2560*C) * ((width c v)⁻¹)^σ,by positivity,?_⟩
  intro m n hn
  have hr' := ready_mono hr (Nat.le_add_right M m)
  have he := point_window h.system hg h.unit h.lower h.upper hψ
    (zoom_mono (Nat.add_le_add_left hn M)) hr' (atSite hr').near
    v.2.1.property hC hw v.2.2 ha hL hσ hσ'
  have hp := zoom_pos (M+m)
  refine enlarge he (by positivity) ?_
  rw [mul_assoc,div_eq_inv_mul,Real.mul_rpow (inv_nonneg.mpr hR.le) (zoom_pos _).le]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (zoom_pos _).le (zoom_mono (Nat.le_add_left m M)) hσ.le)
    (by positivity)) (by positivity)

theorem Sample.powers (h : Sample μ V δ ℓ K ψ) (hH : Powers μ.toMeasure H)
    (v : Mark.Leg) (M k : ℕ) :
    ∃ e ≥ (0:ℝ), ∀ m : ℕ, Second μ.toMeasure ((H^k) * ordinaryAt ψ δ v (M+m))
      (((m:ℝ)+1)*e) := by
  obtain ⟨Q,hψ⟩ := h.probe
  obtain ⟨e,he,ht⟩ := extra_smooth h.system (hH.power k) hψ v.1 v.2.2
    v.2.1.property h.upper
  refine ⟨((M:ℝ)+1)*e,by positivity,fun m => enlarge (ht (M+m)) (by positivity) ?_⟩
  rw [Nat.cast_add,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ he
  nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_nonneg (α := ℝ) M)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer
end
