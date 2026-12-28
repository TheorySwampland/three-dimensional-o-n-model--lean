module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Cycle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average.Location
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A component without ordinary ends is either a vacuum cycle or
a path with two field ends. For each positive order the cycle cost
fits into the same small multiple of the trial clock moment. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Cycle

open StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.Susceptibility.Average (Rotor)
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open NonGaussian.Relative (block block_card duration duration_pos)
open NonGaussian.Relative.Weak (State)
open NonGaussian.NearLeg (width width_pos)
open Twist.Row.Retain.Weak (Interior)
open Time.Average (Closed Located moment Packed Piece)

variable {ρ H θ U : ℝ} {s k : ℕ}

private theorem price (o : Site) (hθ : 0 < θ) (hU : 1 ≤ U) (hH : H ≤ θ * U) (hk : 0 < k) :
    ((block o s).card:ℝ)^k * (H * width (XY.freeState betaChi) ρ s ^ k) +
      θ * (U * duration (XY.freeState betaChi) ρ s)^k ≤
      2 * θ * (U * duration (XY.freeState betaChi) ρ s)^k := by
  have hc : H ≤ θ * U^k := hH.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hU hk.ne') hθ.le)
  have hl := mul_le_mul_of_nonneg_right hc
    (pow_nonneg (duration_pos free_at_chi ρ s).le k)
  rw [block_card,mul_left_comm,← mul_pow]
  change H * duration (XY.freeState betaChi) ρ s ^ k + _ ≤ _
  rw [mul_pow U,← mul_assoc θ,← mul_assoc (2*θ),mul_assoc 2]
  exact (add_le_add_left hl _).trans_eq (by ring)

theorem closed (hρ : 0 ≤ ρ) (hr : ρ < 3) (m n : ℕ) :
    ∃ (H : ℝ) (j : ℕ), 1 ≤ H ∧ ∀ N : ℕ, ∃ δ : ℝ, 0 < δ ∧
    ∀ {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
      (R : Rotor V E) (P : Site → V) {o : Site} {s l : ℕ} {θ U : ℝ},
      s ≤ N → s = n+(l+1) → j ≤ l →
      Interior (XY.freeState betaChi) (State.ofGraph R.base 1 P) (block o s) δ →
      0 < θ → θ ≤ 1 → 1 ≤ U → H ≤ θ * U →
      (∀ k, 0 < k → k ≤ m → moment (Trail.expectation R) P (block o s) k ≤
        θ * (U * duration (XY.freeState betaChi) ρ s)^k) →
      ∀ y : Site, Closed (block o s) P R (Located (block o s) P ((2^l:ℕ):ℝ) y) m θ
        (U * duration (XY.freeState betaChi) ρ s) := by
  obtain ⟨H,j,hH,h⟩ := bound hρ hr m n
  refine ⟨H,j,hH,fun N => ?_⟩
  obtain ⟨δ,hδ,hb⟩ := h N
  refine ⟨δ,hδ,?_⟩
  intro V E _ _ _ R P o s l θ U hs he hl hi hθ hθ' hU hu hm y
  refine ⟨Located.hereditary (block o s) P ((2^l:ℕ):ℝ) y,hθ.le,hθ',
    mul_nonneg (zero_le_one.trans hU) (duration_pos free_at_chi ρ s).le,?_⟩
  intro k hk hk'
  refine Packed.mono (Piece.closed
    (mul_nonneg (zero_le_one.trans hH) (pow_nonneg (width_pos free_at_chi ρ s).le k))
    ?_ (hm k hk hk')) (price o hθ hU hu hk)
  intro L hL hlen A B hperm hlen'
  obtain ⟨X,Y,rfl,rfl,hx,hsp⟩ := hL.labels hperm
  have hxy : X.length + Y.length = k := by
    simpa only [List.length_append,List.length_map] using hperm.length_eq.symm.trans hlen
  rw [List.length_map,List.length_map] at hlen'
  rw [Nat.cast_pow,Nat.cast_two] at hsp
  have hv := hb R P hs he hl hi X Y hlen' (hxy.le.trans hk') (fun x h => (hx x h).1) hsp
  rwa [hxy] at hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Cycle
