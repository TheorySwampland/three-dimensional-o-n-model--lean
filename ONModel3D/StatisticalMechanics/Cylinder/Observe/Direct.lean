module

public import ONModel3D.StatisticalMechanics.Cylinder.Observe.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Truncation.Density
import Mathlib.Tactic

/-! Projection of the full weak limit gives the untransformed Hellinger observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Observe

open Filter MeasureTheory
open Mehler (Label)
open Restriction (H)
open Direction (column north)
open Truncation (Space amplitude tail shifted)
open scoped Topology BoundedContinuousFunction

variable {N : ℕ+} {S : Finset Label} {β ρ A : ℝ} {r R : ℕ}

variable {L : ℕ → ℕ+} {u : ℕ → GroupO N}
  {y : ∀ n, Square (L n)} {x : Rotor.Field N} {g : H N} {τ : Momentum → ℂ}

theorem direct (h : Weak N β ρ A r R) (hL : Tendsto L atTop Shape.widths)
    (f : Space N S →ᵇ ℝ) :
    Tendsto (fun n => ∫ z, f (Reading.X S A z) *
      (Affinity.U N (L n) β r z * Affinity.U N (L n) β R z) ∂Facing.reference N (L n) β)
      atTop (𝓝 (tail N S r R * ∫ p, f p * (amplitude ρ r p * amplitude ρ R p)
        ∂Truncation.reference N S)) := by
  have ht := (h S (f.compContinuous ⟨_, Reading.continuous_proj N S⟩)).comp hL
  simpa only [Function.comp_def, BoundedContinuousFunction.compContinuous_apply,
    ContinuousMap.coe_mk, proj_embed, Reading.X] using ht

theorem read (hβ : 0 ≤ β) (hr : 0 < r) (hR : 0 < R)
    (h : Weak N β ρ A r R) (h' : Weak N β ρ A R R)
    (hL : Tendsto L atTop Shape.widths) (S : Finset Label) :
    Hellinger.Read (fun n => Facing.reference N (L n) β)
      (fun _ => Reading.X S A)
      (fun n => Affinity.U N (L n) β r) (fun n => Affinity.U N (L n) β R)
      (Truncation.reference N S) (amplitude ρ r) (amplitude ρ R) (tail N S r R) := by
  refine ⟨?_, fun f => ?_, direct h hL⟩
  · filter_upwards [hL.eventually Shape.even] with n hn
    exact ⟨(Affinity.U _ _ _ _).continuous.measurable, (Affinity.U _ _ _ _).continuous.measurable,
      Affinity.norm_facing N hβ hn hr, Affinity.norm_facing N hβ hn hR⟩
  · simpa only [sq, Truncation.tail_self N S hR, one_mul] using direct h' hL f

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Observe
end
