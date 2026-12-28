module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Angle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Cover
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Choosing a stable time axis at each real angle -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Shear

open QFTInfra.Foundation
open Grid (turn)

variable {t j : Fin 3} {n : ℕ} {N γ : ℝ} {x : Config 2 n}

theorem projection_swap (t j : Fin 3) (u : Point 2) :
    projection j t u = projection t j u := by
  apply (sq_eq_sq₀ (projection_nonneg ..) (projection_nonneg ..)).mp
  rw [projection, projection, length_sq, length_sq, add_comm]

theorem dot_turn (h : t ≠ j) (θ : ℝ) (u v : Point 2) :
    dot t j (turn (plane h θ) u) (turn (plane h θ) v) = dot t j u v := by
  simp only [dot, turn_plane_first, turn_plane_second]
  linear_combination (u t * v t + u j * v j) * Real.sin_sq_add_cos_sq θ

theorem Good.rotate (hg : Good t j γ x) (h : t ≠ j) (θ : ℝ) :
    Good t j γ (Shear.rotate h θ x) := by
  intro i k a b
  simp only [Shear.rotate, Function.comp_apply, ← Grid.turn_sub, projection_turn, dot_turn]
  exact hg i k a b

private theorem regular_choice {u v : Point 2} (hg : 0 ≤ γ)
    (hd : 20*γ*(projection t j u * projection t j v) ≤ |dot t j u v|)
    (hu : |u t| < 4*γ*projection t j u) (hv : |v j| < 4*γ*projection t j v) : False := by
  have hu' : 0 < projection t j u := by
    rcases (projection_nonneg t j u).eq_or_lt with h | h
    · rw [← h, mul_zero] at hu
      exact False.elim ((abs_nonneg _).not_gt hu)
    exact h
  have hv' : 0 < projection t j v := by
    rcases (projection_nonneg t j v).eq_or_lt with h | h
    · rw [← h, mul_zero] at hv
      exact False.elim ((abs_nonneg _).not_gt hv)
    exact h
  have h₁ := (mul_le_mul_of_nonneg_left (projection_first t j v) (abs_nonneg (u t))).trans_lt
    (mul_lt_mul_of_pos_right hu hv')
  have h₂ := (mul_le_mul_of_nonneg_right (projection_second t j u) (abs_nonneg (v j))).trans_lt
    (mul_lt_mul_of_pos_left hv hu')
  have hd' := hd.trans (abs_add_le (u t * v t) (u j * v j))
  rw [abs_mul, abs_mul] at hd'
  linarith only [h₁,h₂,hd',mul_nonneg hg (mul_pos hu' hv').le]

theorem Good.choice (hx : Good t j γ x) (hg : 0 ≤ γ) :
    Regular t j (4*γ) x ∨ Regular j t (4*γ) x := by
  by_cases h : Regular t j (4*γ) x
  · exact Or.inl h
  obtain ⟨i,hi⟩ := Classical.not_forall.mp h
  obtain ⟨k,hik⟩ := Classical.not_forall.mp hi
  right
  intro a b
  rw [projection_swap]
  exact le_of_not_gt fun hab => regular_choice hg (hx i k a b) (not_le.mp hik) hab

theorem rotate_swap (h : t ≠ j) (θ : ℝ) (x : Config 2 n) :
    rotate h θ x = rotate h.symm (-θ) x := by
  funext k i
  simp only [rotate, Function.comp_apply]
  by_cases hi : i = t
  · rw [hi, turn_plane_first, turn_plane_second, Real.cos_neg, Real.sin_neg]
    ring
  by_cases hi' : i = j
  · rw [hi', turn_plane_second, turn_plane_first, Real.cos_neg, Real.sin_neg]
    ring
  rw [turn_other h _ _ hi hi', turn_other h.symm _ _ hi' hi]

theorem turn_variation (h : t ≠ j) (u : Point 2) (θ φ : ℝ) :
    |turn (plane h θ) u t - turn (plane h φ) u t| ≤
      2 * |φ-θ| * projection t j u := by
  rw [turn_plane_first, turn_plane_first,
    show Real.cos θ * u t + Real.sin θ * u j - (Real.cos φ * u t + Real.sin φ * u j) =
      (Real.cos θ - Real.cos φ) * u t + (Real.sin θ - Real.sin φ) * u j by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_sub_comm φ θ, two_mul, add_mul]
  exact add_le_add
    (mul_le_mul (Real.abs_cos_sub_cos_le θ φ) (projection_first _ _ _)
      (abs_nonneg _) (abs_nonneg _))
    (mul_le_mul (Real.abs_sin_sub_sin_le θ φ) (projection_second _ _ _)
      (abs_nonneg _) (abs_nonneg _))

variable {θ φ : ℝ}

theorem regular_near (h : t ≠ j) (hr : Regular t j (4*γ) (rotate h θ x))
    (hφ : |φ-θ| ≤ γ) : Regular t j (2*γ) (rotate h φ x) := by
  intro i k
  have ht := hr i k
  rw [rotate, Function.comp_apply, Function.comp_apply, ← Grid.turn_sub, projection_turn,
    ← Pi.sub_apply, ← Grid.turn_sub] at ht ⊢
  let u := x i - x k
  have hu := turn_variation h u θ φ
  have hb := abs_add_le (turn (plane h θ) u t - turn (plane h φ) u t)
    (turn (plane h φ) u t)
  rw [sub_add_cancel] at hb
  have hv := mul_le_mul_of_nonneg_right hφ (projection_nonneg t j u)
  linarith only [ht, hu, hb, hv]

theorem regular_near_swap (h : t ≠ j) (hr : Regular j t (4*γ) (rotate h θ x))
    (hφ : |φ-θ| ≤ γ) : Regular j t (2*γ) (rotate h φ x) := by
  rw [rotate_swap] at hr ⊢
  exact regular_near h.symm hr (by rw [neg_sub_neg, abs_sub_comm]; exact hφ)

theorem margin (hN : 2000 ≤ N) : 2*(N^121)⁻¹ ≤ gamma N := by
  have hp : 0 < N := by linarith
  rw [gamma, show 121 = 120+1 from rfl, pow_succ, mul_inv]
  have h : 2*N⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hp, one_mul]
    linarith
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (N^120)⁻¹)]

theorem Good.axis (hg : Good t j (gamma N) x) (h : t ≠ j) (hN : 2000 ≤ N) (θ : ℝ) :
    (Regular t j (4*gamma N) (Shear.rotate h θ x) ∧
      ∀ φ, |φ-θ| ≤ 2*(N^121)⁻¹ → Regular t j (2*gamma N) (Shear.rotate h φ x)) ∨
    (Regular j t (4*gamma N) (Shear.rotate h θ x) ∧
      ∀ φ, |φ-θ| ≤ 2*(N^121)⁻¹ → Regular j t (2*gamma N) (Shear.rotate h φ x)) := by
  have hp : 0 < N := by linarith
  rcases (hg.rotate h θ).choice (by unfold gamma; positivity) with hr | hr
  · exact Or.inl ⟨hr, fun _ hφ => regular_near h hr (hφ.trans (margin hN))⟩
  · exact Or.inr ⟨hr, fun _ hφ => regular_near_swap h hr (hφ.trans (margin hN))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Shear
end
