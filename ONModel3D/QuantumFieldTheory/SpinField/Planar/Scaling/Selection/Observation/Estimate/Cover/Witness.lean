module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Reach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Nested prediction boxes at a fixed fraction of a flat radius.
The integer divisions still leave room for all spectator cubes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover

open Critical
open Stress.Fixed.Construction (Apart)
open Speed (spacing)

def stepRadius (H J : ℕ) := H/(16*J)

variable {n H J m M : ℕ} {a : Spacing} {x : Fin n → Site} {K t : ℝ}
    {z : Site} {d : ℤ}

theorem step_upper (H J : ℕ) : 16*J*stepRadius H J ≤ H :=
  Nat.mul_div_le H (16*J)

theorem step_bounds (hj : 4096 ≤ J) (hH : 32*J ≤ H) :
    2 ≤ stepRadius H J ∧ H ≤ 32*J*stepRadius H J := by
  have hp : 0 < 16*J := by omega
  have ht : 2 ≤ stepRadius H J := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  refine ⟨ht,?_⟩
  have hh : H ≤ H % (16*J) + 16*J*stepRadius H J := (Nat.mod_add_div H _).symm.le
  have hr := (Nat.mod_lt H hp).le.trans (Nat.le_mul_of_pos_right (16*J) (by omega :
    0 < stepRadius H J))
  exact hh.trans ((Nat.add_le_add_right hr _).trans_eq (by ring))

theorem Layout.large_step (p : Layout m H M x) (hj : 4096 ≤ J) (hm : 16*J ≤ m) :
    4096 ≤ m ∧ 32*J ≤ H := by
  have h := p.room
  omega

theorem Layout.witness (p : Layout m H M x) (hj : 4096 ≤ J)
    (hH : 32*J ≤ H) (hu : a.val * H ≤ 1) (hk : 1 ≤ K) :
    let θ := stepRadius H J
    2 ≤ θ ∧ H ≤ 32*J*θ ∧ J*θ ≤ meshRadius a ∧ 16*θ ≤ ⌈K/a.val⌉₊ ∧
      Apart x (J*θ) ∧ ∀ i j, i ≠ j → 20*(θ:ℝ) < ‖x i - x j‖ := by
  intro θ
  obtain ⟨ht,hr⟩ := step_bounds hj hH
  have hl : 16*(J*θ) ≤ H := by rw [← mul_assoc]; exact step_upper H J
  have hm : H ≤ meshRadius a := by
    refine le_trans (Nat.le_floor ?_) (le_max_right _ _)
    rw [← one_div,le_div_iff₀' a.property]
    exact hu
  have hv : 16*θ ≤ H :=
    (Nat.mul_le_mul_left 16 (Nat.le_mul_of_pos_left θ (by omega : 0 < J))).trans hl
  have he : H ≤ ⌈K/a.val⌉₊ := by
    apply Nat.cast_le (α := ℝ) |>.mp
    exact ((le_div_iff₀' a.property).mpr (hu.trans hk)).trans (Nat.le_ceil _)
  have hc : 16 * (↑(J*θ : ℕ):ℝ) ≤ H := by exact_mod_cast hl
  have h₁ : (16:ℝ)*θ ≤ H := by exact_mod_cast hv
  refine ⟨ht,hr,(Nat.le_mul_of_pos_left _ (by decide : 0 < 16)).trans (hl.trans hm),
    hv.trans he,fun i j hij => ?_,fun i j hij => ?_⟩
  · linarith only [hc,p.apart i j hij,Nat.cast_nonneg (α := ℝ) H]
  · rw [← dist_eq_norm]
    linarith only [h₁,p.apart i j hij,Nat.cast_nonneg (α := ℝ) θ]

theorem Layout.reach_near (p : Layout m H M x) (hj : 4096 ≤ J) (hm : 16*J ≤ m)
    (hu : (spacing t).val * H ≤ 1) (hz : z ∈ offsets (spacing t) m M d)
    (hr : reach t d ≤ stepRadius H J) :
    z ∈ box H ∧ Real.exp d ≤ 1 := by
  obtain ⟨_,h₁,_,_,h₂⟩ := reach_bounds (p.large_step hj hm).1 hz
  have h₃ : 2048 * reach t d ≤ H :=
    (Nat.mul_le_mul (by omega) hr).trans (step_upper H J)
  refine ⟨box_le h₃ h₂,?_⟩
  have h₄ : 2048 * (reach t d:ℝ) ≤ H := by exact_mod_cast h₃
  have h₅ := mul_le_mul_of_nonneg_left h₄ (spacing t).property.le
  linarith only [h₅,hu,h₁,Real.exp_pos d]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover
end
