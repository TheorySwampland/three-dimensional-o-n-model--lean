module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Relative.Reach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Relative.Rate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A uniform physical bound on the unchanged exterior yields one geometric coefficient estimate for the relative evolution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar.Interaction.Boundary

open Finset
open Joining.Precision.Partition (free free_disjoint)
open Shield.Frontier.Letter (Attached)
open scoped Classical

variable {N : Site → Finset Site} {X Y Z L A B C D U W : Finset Site} {m n : ℕ}

variable {a θ ρ z M K : ℝ}
    (ha : 0 ≤ a) (hθ : 0 ≤ θ) (hρ : 0 < ρ) (hl : ρ ≤ 1) (ht : θ ≤ ρ)

open Real (exp)
variable {d : ℕ} {r u : ℝ}
    (hr : 0 < r) (hd : u+u ≤ r*d) (hz : Disjoint Z W)

def domainFactor (d : ℕ) (a ρ : ℝ) (Z : Finset Site) : ℝ :=
  exp (2*(2*(a*ρ))*(box d).card*Z.card)

include hr hd hz ha hθ hρ hl ht in
theorem total_bound (n : ℕ) (f : Finset Site → Finset Site → ℝ)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hs : exp (2*(2*(a*ρ))*(box d).card) ≤ 2)
    (hf : ∀ B ⊆ W, ∀ A ∈ limited (W \ B) n, f B A ≠ 0 → Reached r u Z B A)
    (hp : ∀ U ∈ regions d Z W, ∀ A ∈ limited U n,
      |∑ D ∈ (unchanged d Z W U).powerset, f (U \ A ∪ D) A| ≤
        M*K^n * (a^U.card * θ^(U \ A).card)) :
    |∑ B ∈ W.powerset, ∑ A ∈ limited (W \ B) n, f B A| ≤
      M * domainFactor d a ρ Z * (K/ρ)^n := by
  rw [anchored hr hd hz n f hf]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine (sum_le_sum fun U hU => (abs_sum_le_sum_abs ..).trans
    (sum_le_sum fun A hA => hp U hU A hA)).trans ?_
  simp only [← mul_sum (a := M*K^n)]
  refine (mul_le_mul_of_nonneg_left (summed ha hθ hρ hl ht W Z d n hs)
    (by positivity : 0 ≤ M * K^n)).trans ?_
  exact le_of_eq (by rw [domainFactor,div_eq_mul_inv,mul_pow]; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar.Interaction.Boundary
end
