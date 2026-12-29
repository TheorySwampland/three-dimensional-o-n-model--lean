module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Insert.Identity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Split
import Mathlib.Tactic.Ring

/-! The inserted slab pays at most the operator norm of its transfer to the
power of its length, with the same diagonal panel cost on the two sides. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle

open Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

variable {A X R U G : Type}
    [Fintype A] [Fintype X] [Fintype R] [DecidableEq R] [Fintype U] [Fintype G]

theorem trace_extend_le (F : A → X → R → ℝ) (M : Matrix (U × G) (R × R) ℝ)
    (T : Matrix (R × R) (R × R) ℝ) (k : ℕ)
    (hGram : ∀ r r' s s', (∑ u, ∑ g, M (u,g) (r,s) * M (u,g) (r',s')) = (T^k) (r,r') (s,s')) :
    (extend F M * (extend F M)ᵀ).trace ≤ ‖T‖^k * (close F * (close F)ᵀ).trace := by
  let v := insertKernel F
  let z : EuclideanSpace ℝ (R × R) := (EuclideanSpace.equiv _ ℝ).symm v
  let w : EuclideanSpace ℝ (R × R) := (EuclideanSpace.equiv _ ℝ).symm ((T^k) *ᵥ v)
  have hz : z.ofLp = insertKernel F := rfl
  have hw : w.ofLp = (T^k) *ᵥ insertKernel F := rfl
  have hinner : inner ℝ w z = insertKernel F ⬝ᵥ ((T^k) *ᵥ insertKernel F) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,hz,hw,star_trivial]
  have hself : ‖z‖^2 = (close F * (close F)ᵀ).trace := by
    rw [← real_inner_self_eq_norm_sq,EuclideanSpace.inner_eq_star_dotProduct,hz,star_trivial,
      trace_close_eq]
  have hpow : ‖T^k‖ ≤ ‖T‖^k := by
    cases k with
    | zero =>
      rw [pow_zero,pow_zero,← l2_opNorm_toEuclideanCLM,map_one]
      exact ContinuousLinearMap.norm_id_le
    | succ k => exact norm_pow_le' T (Nat.succ_pos k)
  have hop : ‖w‖ ≤ ‖T‖^k * ‖z‖ :=
    ((T^k).l2_opNorm_mulVec z).trans (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))
  rw [trace_extend_eq F M (T^k) hGram,← hinner,← hself]
  calc
    inner ℝ w z ≤ ‖w‖ * ‖z‖ := real_inner_le_norm _ _
    _ ≤ (‖T‖^k * ‖z‖) * ‖z‖ := mul_le_mul_of_nonneg_right hop (norm_nonneg _)
    _ = _ := by ring

private theorem trace_extend_mul_le (F : A → X → R → ℝ) (M : Matrix (U × G) (R × R) ℝ)
    (T : Matrix (R × R) (R × R) ℝ) (k : ℕ)
    (hGram : ∀ r r' s s', (∑ u, ∑ g, M (u,g) (r,s) * M (u,g) (r',s')) = (T^k) (r,r') (s,s')) :
    (close F * (close F)ᵀ).trace * (extend F M * (extend F M)ᵀ).trace ≤
      ‖T‖^k * (close F * (close F)ᵀ).trace^2 := by
  have hn : 0 ≤ (close F * (close F)ᵀ).trace := by
    rw [trace_close_eq]
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  exact (mul_le_mul_of_nonneg_left (trace_extend_le F M T k hGram) hn).trans_eq (by ring)

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem mass_split_extend_relabel (F : A → X → R → ℝ) (M : Matrix (U × G) (R × R) ℝ)
    (T : Matrix (R × R) (R × R) ℝ) (k : ℕ)
    (hGram : ∀ r r' s s', (∑ u, ∑ g, M (u,g) (r,s) * M (u,g) (r',s')) = (T^k) (r,r') (s,s'))
    (l : I ≃ (X × X) × (X × X)) (r : J ≃ ((X × X) × U) × ((X × X) × U)) :
    Balance.Joint.mass ((split (close F) (extend F M)).submatrix l r) ≤
      ‖T‖^k * (close F * (close F)ᵀ).trace^2 :=
  (mass_split_relabel (close F) (extend F M) l r).trans (trace_extend_mul_le F M T k hGram)

theorem mass_split_extend_transpose_relabel (F : A → X → R → ℝ) (M : Matrix (U × G) (R × R) ℝ)
    (T : Matrix (R × R) (R × R) ℝ) (k : ℕ)
    (hGram : ∀ r r' s s', (∑ u, ∑ g, M (u,g) (r,s) * M (u,g) (r',s')) = (T^k) (r,r') (s,s'))
    (l : I ≃ ((X × X) × U) × ((X × X) × U)) (r : J ≃ (X × X) × (X × X)) :
    Balance.Joint.mass ((split (close F) (extend F M))ᵀ.submatrix l r) ≤
      ‖T‖^k * (close F * (close F)ᵀ).trace^2 :=
  (mass_split_transpose_relabel (close F) (extend F M) l r).trans (trace_extend_mul_le F M T k hGram)

theorem mass_split_extend [DecidableEq X] [DecidableEq U]
    (F : A → X → R → ℝ) (M : Matrix (U × G) (R × R) ℝ)
    (T : Matrix (R × R) (R × R) ℝ) (k : ℕ)
    (hGram : ∀ r r' s s', (∑ u, ∑ g, M (u,g) (r,s) * M (u,g) (r',s')) = (T^k) (r,r') (s,s')) :
    Balance.Joint.mass (split (close F) (extend F M)) ≤ ‖T‖^k * (close F * (close F)ᵀ).trace^2 :=
  mass_split_extend_relabel F M T k hGram (Equiv.refl _) (Equiv.refl _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle
end
