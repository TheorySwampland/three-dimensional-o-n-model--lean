module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Overlap.Face
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The support of the discarded report lies inside a thin band of
lattice layers. The additive reciprocal radius accounts for rounding. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Touch

open Finset Real StatisticalMechanics
open Equator.Window.Bridge Equator.Window.Bridge.Overlap

variable {r : ℕ} {c : Site} {V : Finset Site} {ε : ℝ}

theorem layer_card (hr : 1 ≤ r) (hε : 0 ≤ ε) (hV : V ⊆ move c (box (7*r)))
    (hL : ∀ x ∈ V, |(x 0:ℝ)| ≤ ε*r) :
    (V.card:ℝ) ≤ 289*(2*ε+1/(r:ℝ))*(r:ℝ)^3 := by
  let n : ℤ := ⌊ε*(r:ℝ)⌋
  let N := Icc (-n) n
  have hn : 0 ≤ n := Int.floor_nonneg.mpr (by positivity)
  have hm (x : Site) (hx : x ∈ V) : x 0 ∈ N := by
    have h₁ : -(x 0) ≤ n := Int.le_floor.mpr (by
      push_cast
      exact (neg_le_abs _).trans (hL x hx))
    have h₂ : x 0 ≤ n := Int.le_floor.mpr ((le_abs_self _).trans (hL x hx))
    exact mem_Icc.mpr ⟨by omega,h₂⟩
  have hc : V.card ≤ N.card*(4*(4*r)+1)^2 := by
    rw [Finset.card_eq_sum_card_fiberwise hm]
    simpa only [nsmul_eq_mul,Nat.cast_id] using
      (sum_le_card_nsmul N (fun z => #{x ∈ V | x 0 = z}) ((4*(4*r)+1)^2)
        (fun z _ => slab_card (cover hV) 0 z))
  have hN : (N.card:ℝ) ≤ 2*ε*r+1 := by
    have hcard : (N.card:ℤ) = 2*n+1 := by
      dsimp only [N]
      rw [Int.card_Icc,Int.toNat_of_nonneg (by omega)]
      ring
    have hcard' : (N.card:ℝ) = 2*(n:ℝ)+1 := by exact_mod_cast hcard
    rw [hcard']
    have hf : (n:ℝ) ≤ ε*r := Int.floor_le _
    linarith only [hf]
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  calc
    _ ≤ (N.card:ℝ)*(4*(4*(r:ℝ))+1)^2 := by exact_mod_cast hc
    _ ≤ (2*ε*r+1)*(17*(r:ℝ))^2 :=
      mul_le_mul hN (pow_le_pow_left₀ (by positivity) (by linarith only [hr']) 2)
        (sq_nonneg _) (by positivity)
    _ = _ := by
      field_simp [(zero_lt_one.trans_le hr').ne']
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Touch
end
