module

public import ONModel3D.StatisticalMechanics.Cylinder.Torque.Estimate
public import ONModel3D.StatisticalMechanics.Cylinder.Parts.Combine
public import ONModel3D.StatisticalMechanics.Cylinder.Block.Definition
import Mathlib.Tactic

/-! Fourth moments of the conditional gradient of the smoothed spin square.
The same constant works for all homogeneous fields and box positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Torque

open Finset MeasureTheory
open Typical (cube cube_inj)
open FixedCenter.Large (prismMap)
open Cylinder.Periodic (T)

variable {N L : ℕ+} {β h K : ℝ} {r n : ℕ} [NeZero r]

def constant (β : ℝ) (r : ℕ) (K : ℝ) :=
  128 * (scale β r ^ 4 + (12*β*(K+1))^4) + 18*K

theorem constant_nonneg (_hβ : 0 < β) (r : ℕ) (hK : 0 ≤ K) :
    0 ≤ constant β r K := by
  unfold constant
  positivity

theorem constant_ge (β : ℝ) (r : ℕ) (K : ℝ) : 18*K ≤ constant β r K :=
  le_add_of_nonneg_left (by positivity)

theorem bound (hβ : 0 < β) (hr : 0 < r) (hL : Even L.val)
    (hn : 0 < n) (hnL : n ≤ L.val) {c : Fin N} (hc : c ≠ 0) (hK : 0 ≤ K)
    {f C : (T (r*L.val) L → Spin N) → T (r*L.val) L → ℝ}
    {D : (T (r*L.val) L → Spin N) → T (r*L.val) L → T (r*L.val) L → ℝ}
    (H : Parts.Input β (prismMap (r*L.val) L.val) h c
      (matrix (prismMap (r*L.val) L.val) n) 0 f C D K) :
    Block.Fourth (Ghost.law N β (prismMap (r*L.val) L.val) h)
      (prismMap (r*L.val) L.val) L.val n (Sign.field β (prismMap (r*L.val) L.val) h)
      f (constant β r K) := by
  let p := prismMap (r*L.val) L.val
  have hcst := constant_ge β r K
  have hzero := Parts.torque_univ c (symm p n)
  refine ⟨fun i => (H.fourth_f i).trans ((by linarith : K ≤ 18*K).trans hcst), ?_,
    (H.global hc hzero).trans (mul_le_mul_of_nonneg_right hcst (sq_nonneg _))⟩
  intro k hk hkL i
  have hi : Set.InjOn p (cube k : Set Site) := cube_inj (Nat.le_mul_of_pos_left _ hr) hkL
  have he (σ : T (r*L.val) L → Spin N) :
      (∑ x ∈ cube k, Sign.field β p h σ (i + p x) * f σ (i + p x)) =
        Blocks.block β p h f (Blocks.box p i k) σ :=
    (Blocks.sum_box hi i (fun j => Blocks.load β p h f σ j)).symm
  change (∫ σ, (∑ x ∈ cube k, Sign.field β p h σ (i + p x) * f σ (i + p x)) ^ 4
    ∂Ghost.law N β p h) ≤ _
  simp_rw [he]
  have hG := torque_bound (h := h) hβ hr hL hn hnL hk hkL c i
  have hY := H.boundary_bound hβ hK hi i
  refine (H.bound_by_boundary hc (Blocks.box p i k)).trans
    ((add_le_add (mul_le_mul_of_nonneg_left (add_le_add hG hY)
      (by norm_num : (0:ℝ) ≤ 128)) le_rfl).trans ?_)
  have h₁ : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h₂ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₆ := pow_le_pow_right₀ h₁ (by decide : 6 ≤ 8)
  have h₈ := le_mul_of_one_le_right (by positivity : 0 ≤ (k:ℝ)^8) (one_le_pow₀ (n := 2) h₂)
  have hy := mul_le_mul_of_nonneg_left h₈ (show (0:ℝ) ≤ (12*β*(K+1))^4 by positivity)
  have hd := mul_le_mul_of_nonneg_left (h₆.trans h₈) hK
  rw [Blocks.box_card hi, Nat.cast_pow, ← pow_mul, constant]
  refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hy)
    (by norm_num : (0:ℝ) ≤ 128)) (mul_le_mul_of_nonneg_left hd
      (by norm_num : (0:ℝ) ≤ 18))).trans_eq ?_
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Torque
end
