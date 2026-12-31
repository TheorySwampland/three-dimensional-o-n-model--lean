module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Orbit.Balance
import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Auxiliary.Marginal
import Mathlib.Tactic.Ring

/-! For each exterior pattern, the two conditional integrals share a
nonnegative factor. The remaining probability normalization is exactly
the partition function of the wire action in the cube. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Orbit

open ExternalField (Profile action)
open ShortArm.Flag (Bond axis)
open Cut (cube outer Factor)
open Resample (put)
open ShortArm.Cross (crossing coupling)
open LeeYang (prior)

variable {N : ℕ+} {Λ : Finset Site} {z : Site} {r : ℕ} {w : Profile N} {D : Finset Bond}
    {β c : ℝ} {ψ : Pattern N Λ → ℝ} {F : Pattern N (box r) → ℝ}

theorem conditional (hβ : 0 ≤ β) (a : Fin N) (hi : cube z r ⊆ Λ)
    (hw : ∀ x, w x a = 0) (hD : D ⊆ outer Λ (cube z r))
    (hψ : Factor a (cube z r) ψ) (σ : Pattern N Λ) (v : Profile N) (E : ℝ)
    (he : ∀ τ, action β Λ w 0 (put hi σ τ) - crossing β a (cube z r) (put hi σ τ) =
      E + action β (box r) v 0 τ)
    (hc : LeeYang.mean (Wire.action β a (box r) v (coupling β a z r (Component.rep D) σ))
      F ≤ c) :
    (∫ τ, sweep a (cube z r) D (Exchange.term β a w (outer Λ (cube z r)) D
      (fun s => ψ s * F (Cut.take hi s))) (put hi σ τ) ∂prior ↥(box r) N) ≤
      c * ∫ τ, sweep a (cube z r) D (Exchange.term β a w (outer Λ (cube z r)) D ψ)
        (put hi σ τ) ∂prior ↥(box r) N := by
  let B := outer Λ (cube z r)
  let b := ψ σ * Flag.weight β B (axis a σ) D * Real.exp E
  let J := coupling β a z r (Component.rep D) σ
  let H := Wire.action β a (box r) v J
  have hb : 0 ≤ b :=
    mul_nonneg (mul_nonneg (hψ.pos σ) (Flag.weight_nonneg hβ _ _ _)) (Real.exp_pos _).le
  have hf (f : Pattern N (box r) → ℝ) (τ : Pattern N (box r)) :
      sweep a (cube z r) D (Exchange.term β a w (outer Λ (cube z r)) D
        (fun s => ψ s * f (Cut.take hi s))) (put hi σ τ) =
          b * (f τ * Real.exp (H τ)) := by
    rw [separate β a hi w D hψ,balance β a hi hw hD,he]
    unfold b B H J Wire.action
    rw [Real.exp_add,Real.exp_add]
    ring
  have hg (τ : Pattern N (box r)) :
      sweep a (cube z r) D (Exchange.term β a w (outer Λ (cube z r)) D ψ)
        (put hi σ τ) = b * Real.exp (H τ) := by
    simpa only [mul_one,one_mul] using hf (fun _ => 1) τ
  simp only [hf F,hg]
  exact scaled hb (Auxiliary.wire_continuous β a (box r) v J) hc

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Orbit
