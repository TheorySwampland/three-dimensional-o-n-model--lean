module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Polygon
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Passing the polygon bound to the transport apertures

The sector average is monotone. The two neighboring apertures of
the comparison grid bound each new diagonal reading, and their
indices cost at most a constant times the new index plus one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation

open Potential Potential.Power Set

variable {M U : ℝ → ℝ → ℝ → ℝ} {c : ℕ → ℝ} {B z : ℝ}

theorem linear_of_geometric (hs : Sector M U B) (hc : Aperture c B)
    (hg : Geometric c B) (hl : Linear (M ∘ c)) (hz : Real.exp z ≤ B) :
    Linear (M ∘ opening z) := by
  obtain ⟨A,hA,ha⟩ := hl
  obtain ⟨D,hD,hd⟩ := hg.index hc
  refine ⟨A * D * (17 + |z|),by positivity,?_⟩
  intro j s
  have hu := (opening_valid hz).valid j
  obtain ⟨k,hk,hk',hi⟩ := hd _ hu
  have ht : |M (opening z j) s s| ≤ A * ((k:ℝ) + 2) := by
    have h₁ := hs.order s s (hc.valid (k+1)) hu hk
    have h₂ := hs.order s s hu (hc.valid k) hk'
    have h₃ := abs_le.mp (ha k s)
    have h₄ := abs_le.mp (ha (k+1) s)
    simp only [Function.comp_apply,Nat.cast_succ] at h₃ h₄
    exact abs_le.mpr (by constructor <;> linarith only [h₁,h₂,h₃,h₄,hA])
  have hj : 1 + |Real.log (opening z j)| ≤ (17 + |z|) * ((j:ℝ) + 1) := by
    rw [opening,Real.log_exp,Window.aperture]
    have hq := abs_sub z (16 * (j:ℝ))
    rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ 16*j)] at hq
    linarith only [hq,mul_nonneg (abs_nonneg z) (Nat.cast_nonneg j : (0:ℝ) ≤ j),
      (Nat.cast_nonneg j : (0:ℝ) ≤ j),abs_nonneg z]
  refine ht.trans ((mul_le_mul_of_nonneg_left (hi.trans (mul_le_mul_of_nonneg_left hj hD))
    hA).trans_eq ?_)
  rw [← mul_assoc A D,← mul_assoc]

theorem linear (hs : Sector M U B) (hc : Aperture c B)
    (hp : Polygon (M ∘ c) c B) (hz : Real.exp z ≤ B) :
    Linear (M ∘ opening z) :=
  linear_of_geometric hs hc (hp.geometric hc) (hp.linear hc) hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation
end
