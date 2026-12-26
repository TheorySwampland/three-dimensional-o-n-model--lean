module

public import ONModel3D.StatisticalMechanics.Cylinder.Truncation.Estimate

/-! Pass from all finite opposite-layer Gaussian readings to the full local affinity law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Truncation

open MeasureTheory Filter Hellinger
open Mehler (Label)
open Restriction (H)
open scoped Topology ComplexConjugate BoundedContinuousFunction

variable {N : ℕ+} {S : Finset Label} {r R M : ℕ} {ρ β : ℝ}
  {g : H N} {x : Rotor.Field N} {τ : Momentum → ℂ}

open Direction (column north)
open AngularLimit (allowance)
open Real

variable {μ ε A : ℝ} {L : ℕ → ℕ+} {u : ℕ → GroupO N} {y : ∀ n, Square (L n)}

/-- Only the equal-time pair and pairs of like parity enter the comparison. -/
def Readings (N : ℕ+) (β ρ A : ℝ) : Prop :=
  ∀ r R M : ℕ, 0 < r → r ≤ R → r + R = 2*M → Observe.Weak N β ρ A r R

theorem compact (hN : 2 ≤ N.val) (hβ : 0 ≤ β) (hρ : 0 < ρ) (hμ : 0 < μ)
    (hi : Angular.Input N β ρ μ) (hA : Shape.Asymptotic N β ρ)
    (hw : Readings N β ρ A) (hr : 0 < r) : Compact.Input N β ρ r := by
  apply Compact.of_convergence
  intro L u y x g τ hL hu hx hτ
  obtain ⟨hz,ha,hn⟩ := Compact.phase hτ
  obtain ⟨C,_,hc⟩ := all_density N hρ hr
  refine passage (C := C) hρ hr g x hz ha hn ?_
  rintro R hR ⟨M,hM⟩ S δ hδ
  exact estimate hN hβ hρ hμ hi hA hr hR hM (hw _ _ _ hr hR hM)
    (hw R R R (hr.trans_le hR) le_rfl (two_mul R).symm)
    hL hu hx hτ (hc R hR S) hδ

theorem local_input (hN : 2 ≤ N.val) (hβ : 0 ≤ β) (hρ : 0 < ρ) (hμ : 0 < μ)
    (hi : Angular.Input N β ρ μ) (hA : Shape.Asymptotic N β ρ)
    (hw : Readings N β ρ A) (hr : 0 < r) : Local.Input N β ρ r :=
  (compact hN hβ hρ hμ hi hA hw hr).local_input hr

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Truncation
end
