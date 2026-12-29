module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Clamp.Gram
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Fit each exterior amplitude with the same normal equation. The
bound is independent of the number of exterior outcomes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Clamp

open Matrix

variable {X I : Type} [Fintype X] [Fintype I] {r : ℝ}

private theorem penalized (W : Matrix X I ℝ) (v : X → ℝ) (z c : I → ℝ)
    (hr : 0 ≤ r) (hn : Wᵀ *ᵥ (v - W *ᵥ z) = r • z) :
    (v - W *ᵥ z) ⬝ᵥ (v - W *ᵥ z) ≤
      (v - W *ᵥ c) ⬝ᵥ (v - W *ᵥ c) + r * (c ⬝ᵥ c) := by
  have nonneg {A : Type} [Fintype A] (x : A → ℝ) : 0 ≤ x ⬝ᵥ x :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  let e := v - W *ᵥ z
  let d := W *ᵥ (z-c)
  have he : v - W *ᵥ c = e + d := by
    dsimp only [e,d]
    rw [mulVec_sub]
    abel
  have hed : e ⬝ᵥ d = r * (z ⬝ᵥ z - z ⬝ᵥ c) := by
    dsimp only [e,d]
    rw [dotProduct_mulVec, ← mulVec_transpose, hn, smul_dotProduct, smul_eq_mul,dotProduct_sub]
  have hz := mul_nonneg hr (nonneg (z-c))
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm c z] at hz
  change e ⬝ᵥ e ≤ _
  rw [he,add_dotProduct,dotProduct_add,dotProduct_add,dotProduct_comm d e,hed]
  linarith only [hz,nonneg d,mul_nonneg hr (nonneg z)]

variable [DecidableEq I] {m : X → ℝ}

theorem fit (hm : ∀ x, 0 ≤ m x) (hr : 0 < r) (a : X → I) (v : X → ℝ) (c : I → ℝ) :
    (∑ x, (v x - (clamp m a r *ᵥ v) x)^2) ≤
      (∑ x, (v x - (wave m a *ᵥ c) x)^2) + r * ∑ i, (c i)^2 := by
  let W := wave m a
  let D := diagonal (fun i => (mass m a i + r)⁻¹)
  let z := D *ᵥ (Wᵀ *ᵥ v)
  have h : Wᵀ *ᵥ (v - W *ᵥ z) = r • z := by
    rw [mulVec_sub,mulVec_mulVec,show Wᵀ * W = _ from gram hm a]
    funext i
    simp only [Pi.sub_apply,mulVec_diagonal,Pi.smul_apply,smul_eq_mul,z,D]
    have hpos : 0 < mass m a i + r := add_pos_of_nonneg_of_pos (mass_nonneg hm a i) hr
    field_simp
    ring
  have hz : clamp m a r *ᵥ v = W *ᵥ z := by
    unfold clamp
    rw [← mulVec_mulVec,← mulVec_mulVec]
  rw [hz]
  simpa only [dotProduct,Pi.sub_apply,sq,W] using penalized W v z c hr.le h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Clamp
end
