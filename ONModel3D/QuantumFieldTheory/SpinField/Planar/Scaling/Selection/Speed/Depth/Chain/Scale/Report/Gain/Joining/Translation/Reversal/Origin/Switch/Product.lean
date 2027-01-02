module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch.Premium
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The ratio of packet costs is a contraction. Requiring a set of sites in the first packet leaves the same contraction after division by the reserved power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop

open Finset
open Precision.Partition (Objects)
open Turn
open Turn.Draw (Marked)
open scoped Classical

variable {m M j N : ℕ} {H q q' K K' ρ B x y : ℝ}
    {X V : Finset Site} {P : Objects}
    {u v : ℕ → Finset Site → ℝ}

open Translation.Packet (packets)
open Acceleration.Register (support)
open Turn.Draw (output)

variable {L : Experiment.Layout m} {A : Finset L.Index}
    {E : ℕ → Objects} {G : ℕ → Finset Site → ℝ → ℝ → Prop}


def packetRatio (ρ : ℝ) (u v : ℕ → Finset Site → ℝ) (j : ℕ)
    (X : Finset Site) (p : Marked) :=
  if X ⊆ Acceleration.Register.support p.1 then
    (∏ Y ∈ p.1, u j Y) / (ρ^X.card * ∏ Y ∈ p.1, v j Y)
  else 0

variable (d : Discount ρ u v)
include d

theorem Discount.contraction (j : ℕ) (X : Finset Site) (p : Marked) :
    |packetRatio ρ u v j X p| ≤ 1 := by
  unfold packetRatio
  split
  · rename_i hx
    have h₁ : 0 < ∏ Y ∈ p.1, v j Y := prod_pos fun Y _ => d.later j Y
    have h₂ : 0 < ρ^X.card * ∏ Y ∈ p.1, v j Y := mul_pos (pow_pos d.pos _) h₁
    have h₃ : 0 < ∏ Y ∈ p.1, u j Y := prod_pos fun Y _ => d.prior j Y
    rw [abs_of_pos (div_pos h₃ h₂),div_le_one h₂]
    exact d.packet j hx
  rw [abs_zero]
  exact zero_le_one

theorem Discount.equalize (j : ℕ) (X : Finset Site) (p : Marked) (x : ℝ) :
    (∏ Y ∈ p.1, u j Y) *
        (if X ⊆ Acceleration.Register.support p.1 then x else 0) / ρ^X.card =
      (∏ Y ∈ p.1, v j Y) * (packetRatio ρ u v j X p * x) := by
  have h₁ : 0 < ∏ Y ∈ p.1, v j Y := prod_pos fun Y _ => d.later j Y
  have h₂ := d.pos
  unfold packetRatio
  split
  · field_simp
  rw [zero_mul,mul_zero,mul_zero,zero_div]

theorem Discount.ordinary (j : ℕ) (p : Marked) (x : ℝ) :
    (∏ Y ∈ p.1, u j Y) * x =
      (∏ Y ∈ p.1, v j Y) * (packetRatio ρ u v j ∅ p * x) := by
  simpa only [empty_subset,ite_true,card_empty,pow_zero,div_one] using d.equalize j ∅ p x

omit d in
theorem empty_ratio (j : ℕ) :
    packetRatio ρ u v j ∅ Draw.empty = 1 := by
  rw [packetRatio,ite_eq_left (empty_subset _),card_empty,pow_zero]
  change (∏ Y ∈ (∅ : Objects), u j Y) / (1 * ∏ Y ∈ (∅ : Objects), v j Y) = 1
  rw [prod_empty,prod_empty,one_mul,div_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop
end
