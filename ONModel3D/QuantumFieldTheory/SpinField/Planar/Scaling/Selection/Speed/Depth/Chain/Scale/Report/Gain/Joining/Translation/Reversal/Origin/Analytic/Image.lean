module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Analytic.Pulse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Analytic.Density
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform control of a reflected template from one analytic multiplier and the true insertion at a fixed scale. No coefficient rate depends on the source radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate

open Finset Filter Network Network.Flow
open Shield.Frontier.Letter.Activation.Record
open UniqueCFT.Rigidity.Arc (Jet)
open Selection.Valuation (reduction reduction_surjective)
open scoped Classical Topology

variable {f g : ℝ → ℝ} {K L C B : ℝ} {n : ℕ}


variable {κ : Type} {F G : Frame κ} {η : Wide} {c : ℝ}
    {p : Flow.Family → Flow.Sphere → ℝ → ℝ}

def InsertionBound (F G : Frame κ) (η : Wide) (c K B : ℝ)
    (p : Flow.Family → Flow.Sphere → ℝ → ℝ) : Prop :=
  ∀ (w : Flow.Family) (q : Flow.Sphere), Legal F.protect F.ratio.val w.2 →
    Budget (p w q) K (B * weightAt G η w q / Transfer.amount c w)

theorem reflected {V : Type} {p : V → Flow.Family → Flow.Sphere → ℝ → ℝ}
    {f : V → ℝ → ℝ} (hk : 1 ≤ K) (hb : 0 ≤ B) (hc : 0 < c)
    (hp : ∀ i, InsertionBound F G η c K B (p i)) (w : Flow.Family)
    (hw : Legal F.protect F.ratio.val w.2) (hC : 1 ≤ C) (hf : ∀ i, Budget (f i) C C)
    (z : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    ∃ L A : ℝ, 1 ≤ L ∧ 0 ≤ A ∧
      ∀ i (q : Flow.Sphere), expense G.ratio.val (pad w q).2 ≤ z →
      ∀ {a u : ℝ}, 0 ≤ a → a ≤ 2*u → ∀ (n : ℕ) (j : Fin (n+1)),
      |remainder n j (a^6 • (Probe.jet n (f i) * (d • Probe.jet n (p i w q))))| ≤
        L^n * A * u^6 := by
  let A := B * (G.diagram.amp w * Real.exp (η.val * z)) / Transfer.amount c w
  have ht : 0 < Transfer.amount c w := pow_pos hc _
  have ha := G.diagram.pos w
  have h₀ : 0 ≤ A := by unfold A; positivity
  refine ⟨2 * max C K,2^6 * d * (C*A),
    one_le_mul_of_one_le_of_one_le one_le_two (hk.trans (le_max_right C K)),
    by positivity,fun i q hq a u he hu n j => ?_⟩
  have hv : B * weightAt G η w q / Transfer.amount c w ≤ A := by
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hb) ht.le
    unfold weightAt
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hq η.nonneg)) ha.le
  exact pulse_budget (hf i) ((hp i w q hw).mono le_rfl hv) hC j he hd hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate
end
