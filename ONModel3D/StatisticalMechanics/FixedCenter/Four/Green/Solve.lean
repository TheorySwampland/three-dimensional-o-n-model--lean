module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Green.Kernel
public import Mathlib.Data.Matrix.Composition

/-! Flatten the block precision back to the site-coordinate indexing
used by Gaussian integration by parts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Green

open Finset

open Matrix
open scoped Matrix.Norms.L2Operator

variable {V κ : Type} [Fintype V] [Fintype κ] [DecidableEq V] [DecidableEq κ]
  {J : V → V → ℝ} {d : V → ℝ} {B : V → Matrix κ κ ℝ} {r : ℝ}

theorem block_apply (J : V → V → ℝ) (d : V → ℝ) (B : V → Matrix κ κ ℝ)
    (u : V × κ → ℝ) (x : V) (k : κ) :
    (compRingEquiv V κ ℝ (blockForm J d B) *ᵥ u) (x,k) =
      d x * u (x,k) + (∑ l, B x k l * u (x,l)) - ∑ y, J x y * u (y,k) := by
  rw [blockForm, map_sub, sub_mulVec, Pi.sub_apply]
  refine congrArg₂ (· - ·) ?_ ?_
  · rw [mulVec, dotProduct, Fintype.sum_prod_type, sum_eq_single_of_mem x (mem_univ x)]
    · simp only [compRingEquiv_apply, comp_apply, diagonal_apply_eq, Matrix.add_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, add_mul, sum_add_distrib]
      simp
    · intro y _ hy
      simp [diagonal_apply_ne _ (Ne.symm hy)]
  · rw [mulVec, dotProduct, Fintype.sum_prod_type]
    exact sum_congr rfl fun y _ => by
      simp [Matrix.one_apply]

omit [Fintype κ] [DecidableEq κ] in
theorem scalar_apply (J : V → V → ℝ) (d : V → ℝ) (u : V → ℝ) (x : V) :
    (scalarForm J d *ᵥ u) x = d x * u x - ∑ y, J x y * u y := by
  rw [scalarForm, sub_mulVec, Pi.sub_apply, mulVec_diagonal]
  rfl

theorem solve_scalar {C : Matrix V V ℝ} (hC : C * scalarForm J d = 1)
    (u w : V → ℝ) (h : ∀ x, d x * u x - ∑ y, J x y * u y = w x) :
    ∀ x, u x = ∑ y, C x y * w y := by
  have he : scalarForm J d *ᵥ u = w := funext fun x => (scalar_apply J d u x).trans (h x)
  have hw : C *ᵥ w = u := by rw [← he, mulVec_mulVec, hC, one_mulVec]
  exact congrFun hw.symm

theorem solve_block {G : Matrix V V (Matrix κ κ ℝ)} (hG : G * blockForm J d B = 1)
    (u w : V × κ → ℝ) (h : ∀ x k, d x * u (x,k) + (∑ l, B x k l * u (x,l)) -
      ∑ y, J x y * u (y,k) = w (x,k)) :
    ∀ x, u x = ∑ y : V × κ, G x.1 y.1 x.2 y.2 * w y := by
  let e := compRingEquiv V κ ℝ
  have he : e (blockForm J d B) *ᵥ u = w :=
    funext fun ⟨x,k⟩ => (block_apply J d B u x k).trans (h x k)
  have hw : e G *ᵥ w = u := by rw [← he, mulVec_mulVec, ← map_mul, hG, map_one, one_mulVec]
  exact congrFun hw.symm

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Green
end
