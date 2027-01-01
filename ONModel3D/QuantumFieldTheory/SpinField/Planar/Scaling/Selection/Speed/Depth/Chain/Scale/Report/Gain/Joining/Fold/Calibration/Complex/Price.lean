module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Complex.Entry
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The product of the exterior norms pays for the moving slots at every Taylor order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Network Network.Flow MeasureTheory Filter Metric
open Scaling.Selection.Letter.Period.Magnetic (N)
open UniqueCFT.Report (Law)
open Pairing (exponent)
open Real (exp)
open Acceleration.Scalar (Hull embed)
open Translation.Reversal (extend extend_norm extend_real)
open scoped Classical Topology

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ : Wide} {B : ℝ} {X : Finset Site} {k l n : ℕ}
    {D : Record F W η θ B X} {T : Reading W} {δ r : ℝ}
    {Ω I Z : Type} [MeasurableSpace Ω] [Fintype I] [Fintype Z] [DecidableEq I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Ω → I → Law Z}
    {q : Law (I → Z)} {c t : ℝ} {g : (I → Z) → ℝ}
    {C ρ : ℝ} {m p : ℕ} {E : Fin p → Type}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {A : ℕ → ContinuousMultilinearMap ℝ E (N W)}
    {V : ContinuousMultilinearMap ℝ E (N W)}
    {v : ℂ → ∀ i, Hull (E i)} {z : ℂ}

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

def slotPrice (v : ∀ i, Hull (E i)) := (2:ℝ)^p * ∏ i, ‖v i‖

theorem slotPrice_nonneg (v : ∀ i, Hull (E i)) : 0 ≤ slotPrice v :=
  mul_nonneg (by positivity) (prod_nonneg fun _ _ => norm_nonneg _)

theorem Decoupled.slot (h : D.Decoupled T c μ Q g) (hq : Base μ Q q δ)
    (hg : ∀ i, g i ∈ Set.Icc 0 1) (hn : X.card ≤ n)
    (hx : ∀ y, V y ∈ grade D.used l)
    (v : ∀ i, Hull (E i)) (hz : z ∈ ball (0:ℂ) r) (k : ℕ) :
    ‖extend (entry T θ V k) v * z^k‖ ≤
      (2*(q.mean g)^(exponent F η c) * (δ⁻¹)^l * ‖V‖ * slotPrice v) *
        (coefficient (charge B δ η θ) n k * r^k) := by
  have he := (extend_norm _).trans
    (mul_le_mul_of_nonneg_left (h.entry_bound hq hg hn hx k) (by positivity))
  have hv := ((extend (entry T θ V k)).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right he (by positivity))
  rw [norm_mul,norm_pow]
  refine (mul_le_mul (le_refl _) (pow_le_pow_left₀ (norm_nonneg z)
    (mem_ball_zero_iff.mp hz).le k) (by positivity) (norm_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_right hv (pow_nonneg
    ((norm_nonneg _).trans (mem_ball_zero_iff.mp hz).le) _)).trans_eq ?_
  unfold slotPrice
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
