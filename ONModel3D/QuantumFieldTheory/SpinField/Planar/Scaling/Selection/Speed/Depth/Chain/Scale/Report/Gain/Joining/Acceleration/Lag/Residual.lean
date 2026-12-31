module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Lag.Offset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An isolated input with zero low reading only sees
the high-band residual. The cost of the delay is fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Lag

open Filter
open scoped Topology


open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Network.Flow.Slot (price price_pos scale shrinkBy Mass Local Room Placement)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Placement (place measurable_place local_place place_price
  shift translate marks_shift)
open Calibration.High (Panel)
variable {κ : Type} {F : Frame κ} {u γ r : ℝ} {η : Wide} {p : Placement F u}
    {h : Room F u η γ} {a n : ℕ}

open Letter.Period.Magnetic.Packing (Grid)

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {U H : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {δ C b D d P : ℝ} {l k : ℕ}
    {m : Panel h p H U} {L L₀ L₁ : U ≃L[ℝ] U}

local notation "E" => Mass F u

def gain (m : Panel h p H U) (a : ℕ) :=
  priceFactor F η a * m.gain * (m.a*γ)^a

variable (w : Collar F u r δ a)

theorem residual (hb : 0 < b) (hr : ((m.a*γ)⁻¹)^(a+n) = (b^d)⁻¹)
    (hg : gain m a ≤ P) (x : E) (hx : m.Q x = 0) (i : Grid l) :
    ‖w.move h i (m.lift n x)‖ ≤ P * (b^d)⁻¹ * ‖x‖ := by
  have hp := priceFactor_pos F η a
  have hu := mul_pos m.positive h.radius
  have he : ((m.a*γ)⁻¹)^n = (m.a*γ)^a * (b^d)⁻¹ := by
    rw [← hr,pow_add,← mul_assoc,← mul_pow,mul_inv_cancel₀ hu.ne',one_pow,one_mul]
  have hs := ((w.move h i).le_of_opNorm_le ((w.cut i).norm_push h) _).trans
    (mul_le_mul_of_nonneg_left (m.high n x hx) hp.le)
  rw [he] at hs
  refine hs.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hg (by positivity : 0 ≤ (b^d)⁻¹)) (norm_nonneg _)))
  unfold gain
  ring

omit [CompleteSpace H] in
theorem distributed (x : U) :
    w.step m l n (m.S x) = ∑ i : Grid l, w.image m n L i (L x) := by
  simp only [Collar.step_apply,Collar.image_apply]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Lag
end
