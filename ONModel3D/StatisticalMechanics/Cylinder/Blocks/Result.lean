module

public import ONModel3D.StatisticalMechanics.Cylinder.Blocks.Combine
import Mathlib.Tactic

/-! Block fourth moments from continuous conditional rotation derivatives and their uniform local bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Blocks

open Finset MeasureTheory Filter
open FixedCenter.Large (prismMap)
open FixedCenter.Large.Spectrum (step)
open QuantumFieldTheory.SpinField.Critical
open PhaseDiagram
open scoped InnerProductSpace Topology

open Cylinder.Periodic (T)

variable {N L : ℕ+} {β h : ℝ}

theorem bound (hβ : 0 < β) {r : ℕ} [NeZero r] (hr : 0 < r) (hL : Even L.val)
    {c : Fin N} (hc : c ≠ 0) {K : ℝ} (hK : 0 ≤ K)
    {f C : (T (r*L.val) L → Spin N) → T (r*L.val) L → ℝ}
    {D : (T (r*L.val) L → Spin N) → T (r*L.val) L → T (r*L.val) L → ℝ}
    (H : Input β (prismMap (r*L.val) L.val) h c f C D K) :
    Radial.Blocks (Ghost.law N β (prismMap (r*L.val) L.val) h)
      (prismMap (r*L.val) L.val) L.val (Sign.field β (prismMap (r*L.val) L.val) h)
      f (constant β r K) := by
  let p := prismMap (r*L.val) L.val
  have hcst := constant_ge β r K
  refine ⟨fun i => (H.fourth_f i).trans ((by linarith : K ≤ 18*K).trans hcst), ?_,
    (H.global hc).trans (mul_le_mul_of_nonneg_right hcst (sq_nonneg _))⟩
  intro k hk hl i
  have hi : Set.InjOn p (Typical.cube k : Set Site) :=
    Typical.cube_inj (Nat.le_mul_of_pos_left _ hr) hl
  have he (σ : T (r*L.val) L → Spin N) :
      (∑ x ∈ Typical.cube k, Sign.field β p h σ (i + p x) * f σ (i + p x)) =
        block β p h f (box p i k) σ :=
    (sum_box hi i (fun j => load β p h f σ j)).symm
  change (∫ σ, (∑ x ∈ Typical.cube k, Sign.field β p h σ (i + p x) * f σ (i + p x)) ^ 4
    ∂Ghost.law N β p h) ≤ _
  simp_rw [he]
  have hh := H.bound_by_boundary hc (box p i k)
  have hG := torque_bound (h := h) hβ hr hL c hk hl i
  have hY := H.boundary_bound hβ hK hi i
  refine hh.trans ((add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add hG hY) (by norm_num : (0:ℝ) ≤ 128)) le_rfl).trans ?_)
  have h₁ : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h₈ := pow_le_pow_right₀ h₁ (by decide : 8 ≤ 10)
  have h₆ := pow_le_pow_right₀ h₁ (by decide : 6 ≤ 10)
  rw [box_card hi, Nat.cast_pow, ← pow_mul, constant]
  have hy := mul_le_mul_of_nonneg_left h₈ (show (0:ℝ) ≤ (12*β*(K+1))^4 by positivity)
  have hd := mul_le_mul_of_nonneg_left h₆ hK
  refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hy)
    (by norm_num : (0:ℝ) ≤ 128)) (mul_le_mul_of_nonneg_left hd
      (by norm_num : (0:ℝ) ≤ 18))).trans_eq ?_
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Blocks
end
