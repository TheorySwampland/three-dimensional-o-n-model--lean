module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Limit.Accuracy
import Mathlib.Tactic.Positivity

/-! Use the raw field Markov identity with the current bounded exterior observation included on the moving side. -/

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

def Exterior (c : ℝ) (w : I → Mark.Leg) (H : Field 2 → ℝ) :=
  ∀ i, Measurable[info (beyond (w i).1 (width c (w i)))] H

variable [Fintype I] [DecidableEq I]

set_option maxHeartbeats 950000 in
theorem Sample.weighted (h : Sample μ V δ ℓ K ψ)
    (hc : 0 < c) (hw : disjoint c w) (hM : ∀ i, ready c (w i) M)
    (hp : Powers μ.toMeasure H) (he : Exterior c w H)
    (hz : ∀ n, Measurable (Z n)) (hb : ∀ n ω, |Z n ω| ≤ 1)
    (hu : ∀ n, Exterior c w (Z n)) :
    Weighted μ.toMeasure H Z (reading μ V δ ℓ c w M) (tests ψ δ w M) := by
  intro S i hi t
  obtain ⟨Q,hψ⟩ := h.probe
  obtain ⟨t₁,D₀,K₀,h₀⟩ := h.prices
  obtain ⟨b,hb₁,hb₂⟩ := moving_bound (ℓ := ℓ) h₀ hc hw hM S
  obtain ⟨b',hb₃,hb₄⟩ := moving_bound (ℓ := ℓ) h₀ hc hw hM (insert i S)
  obtain ⟨σ,hσ,e,h₁,h₂⟩ := h.accurate hc (hM i)
  let F := tests ψ δ w M
  let X := H * fixed F (insert i S) t
  let Y := reading μ V δ ℓ c w M
  let R := width c (w i)
  let U := fun m => shadow μ (F i m) (w i).1 R
  have hX : Powers μ.toMeasure X := hp.mul
    (Powers.prod (fun _ _ => smooth_powers h.system _ _ _ _ _))
  have hF (m) : Powers μ.toMeasure (F i m) := smooth_powers h.system _ _ _ _ _
  have hG (n) : Second μ.toMeasure (moving Y S n * Z n) b :=
    second_right (hb₂ n) (hz n) (hb n)
  have hV (n) : Second μ.toMeasure (Y i n * (moving Y S n * Z n)) b' := by
    rw [← mul_assoc,← moving_insert _ hi]
    exact second_right (hb₄ n) (hz n) (hb n)
  refine replace (U := U) hX hF (fun n => (reading_capped μ V δ ℓ c (w i) (M+n)).mem)
    (fun m => shadow_mem (hF m).mem) hG hV hb₁ hb₃ h₁ hσ h₂ (h.powers hX (w i) M) ?_
  intro m n T hT
  have hcut := cut_second hX.1 hT.le (hG n) hb₁
  have hx : Measurable[info (beyond (w i).1 R)] X :=
    (he i).mul (tests_away hψ hM hc hw δ t i S)
  exact pair (h.markov _ _ (width_pos hc _)) (tests_inside hψ hM δ i m)
    ((keep_measurable hx T).mul
      ((reading_away μ V δ ℓ hc hw M n hi).mul (hu n i))) (hF m).mem hcut.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer
end
