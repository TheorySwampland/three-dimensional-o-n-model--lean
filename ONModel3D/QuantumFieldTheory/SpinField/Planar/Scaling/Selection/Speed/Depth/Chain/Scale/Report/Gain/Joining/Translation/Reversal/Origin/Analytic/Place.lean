module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Analytic.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Analytic.Sum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Combine the density with the velocity on the same stationary curve, keeping one coefficient rate for all orders. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate

open Finset Filter Network Network.Flow
open Shield.Frontier.Letter.Activation.Record
open Joint.Density (sheet scalar sheet_analytic sheet_base)
open Shield.Spectator.Family (Across along_analytic along_zero)
open scoped Classical Topology

variable {κ P : Type} [MeasurableSpace P]
    {F G : Frame κ} {o : F.Tables} {d : ℕ}
    (t : Grade.Gain F o) (η : Wide) {x : (Fin d → ℝ) → Table.Map F.Tone}
    (hx : AnalyticAt ℝ x 0) (hb : x 0 = F.slice t.sheet η.width)
    {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {δ : V → X} (hd : ∀ i, ‖δ i‖ ≤ 1)
    {γ : X → Fin d → ℝ} (hγ : AnalyticAt ℝ γ 0) (h₀ : γ 0 = 0)
    {v : V → ℝ → Fin d → ℝ} (hv : Across δ v)
    (hr : G.ratio.val = F.ratio.val) (hc : t.a*F.cost ≤ G.cost)

set_option maxHeartbeats 1500000

local notation "R₀" => (fun u => Start.Contact.raw F o η ((t.down ∘ x) ∘ along γ δ u))

variable {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {T : Tuning κ} {W : Flow.Family → ℝ}
    (hf : Fit F) (S : F.Solvable ι T d o W)

local notation "P₀" => (fun u (w : Flow.Family) (q : Flow.Sphere) (i : Fin d) (z : ℝ) =>
  S.density.form (R₀ u z) (w,q,i))


def place (γ v : ℝ → Fin d → ℝ) (w : Flow.Family) (q : Flow.Sphere) (z : ℝ) :=
  ∑ i, v z i * S.density.form (Start.Contact.raw F o η ((t.down ∘ x) ∘ γ) z) (w,q,i)

include hx hb hd hγ h₀ hv hr hc hf

theorem ray_place :
    ∃ K B : ℝ, 1 ≤ K ∧ 0 ≤ B ∧ ∀ u (w : Flow.Family) (q : Flow.Sphere),
      Legal F.protect F.ratio.val w.2 →
        Budget (place t η (x := x) S (along γ δ u) (v u) w q) K
          (B * weightAt G η w q / Transfer.amount t.a w) := by
  obtain ⟨C,hC,h⟩ := ray_density t η hx hb hd hγ h₀ hr hc hf S
  obtain ⟨L,hL,hv'⟩ := across_vector hd hv
  have hk := one_le_mul_of_one_le_of_one_le one_le_two (hL.trans (le_max_left L C))
  have hp := F.cost_pos
  refine ⟨2 * max L C,(d:ℝ) * (L * (C * F.cost)),hk,by positivity,fun u w q hw => ?_⟩
  have hh := Budget.sum (u := fun i z => v u z i * P₀ u w q i z)
    (A := fun _ => L * (C * F.cost * weightAt G η w q / Transfer.amount t.a w))
    (zero_le_one.trans hk) (fun i => (hv' u i).mul (h u w q hw i))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  exact hh.mono le_rfl (le_of_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate
end
