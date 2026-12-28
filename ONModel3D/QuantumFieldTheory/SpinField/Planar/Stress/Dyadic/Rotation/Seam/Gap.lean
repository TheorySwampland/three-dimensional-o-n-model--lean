module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Seam.Variation

/-! # The two complex shear curves preserve a directed gap -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Seam

open Real QFTInfra.Foundation
open Shear (projection)
open Grid (turn)

variable {t j : Fin 3} {N : ℝ} {s : ℂ} {x y : Point 2}

theorem moved_gap (h : t ≠ j) (hn : 2000 ≤ N) (hs : ‖s‖ < 4)
    (hxy : exp (-(N^6)) ≤ y t - x t) :
    let T := moved t j ((((N^4)⁻¹:ℝ):ℂ)*s) y - moved t j ((((N^4)⁻¹:ℝ):ℂ)*s) x
    exp (-(2*N^6)) ≤ (T t).re ∧ |(T j).im| ≤ (T t).re / 2 ∧
      ∀ k : Fin 3, k ≠ t → k ≠ j → (T k).im = 0 := by
  have hp : 1 ≤ N := by linarith only [hn]
  have hd : 0 < (y-x) t := (exp_pos _).trans_le hxy
  have h₁ : (N^3)⁻¹ * (y-x) t ≤ (y-x) t :=
    mul_le_of_le_one_left hd.le (inv_le_one_of_one_le₀ (one_le_pow₀ hp))
  have h₂ := shear_size hn hs (u := (y-x) t) (abs_of_pos hd).le h₁
  rw [moved_sub]
  dsimp only
  rw [moved_first h, moved_second, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, zero_add]
  refine ⟨le_trans ?_ hxy, ((Complex.abs_im_le_norm _).trans h₂).trans (by linarith only [hd]), ?_⟩
  · exact exp_le_exp.mpr (by linarith only [show 0 ≤ N^6 by positivity])
  · intro k _ hk
    rw [moved_other _ _ _ hk, Complex.ofReal_im]

theorem turned_gap (h : t ≠ j) (hn : 2000 ≤ N) (hs : ‖s‖ < 4) (θ : ℝ)
    (hxy : exp (-(N^6)) ≤ projection t j (y-x))
    (hθ : (N^3)⁻¹ * projection t j (y-x) ≤
      turn (plane h θ) y t - turn (plane h θ) x t) :
    let T := turned h θ (moved t j ((((N^4)⁻¹:ℝ):ℂ)*s) y) -
      turned h θ (moved t j ((((N^4)⁻¹:ℝ):ℂ)*s) x)
    exp (-(2*N^6)) ≤ (T t).re ∧ |(T j).im| ≤ (T t).re / 2 ∧
      ∀ k : Fin 3, k ≠ t → k ≠ j → (T k).im = 0 := by
  have hp : 0 < N := by linarith only [hn]
  let u := y-x
  have he : (N^3)⁻¹ * projection t j u ≤ turn (plane h θ) u t := by
    unfold u
    rw [Grid.turn_sub]
    exact hθ
  have hd := ((enough_gap hn).trans (mul_le_mul_of_nonneg_left hxy
    (by positivity : 0 ≤ (N^3)⁻¹))).trans he
  have ht := shear_size hn hs (Shear.projection_first t j u) he
  have hu (a : ℝ) (ha : |a| ≤ 1) :
      ‖(a:ℂ) * ((((N^4)⁻¹:ℝ):ℂ) * s * (u t:ℂ))‖ ≤ turn (plane h θ) u t / 4 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans ht
  have hv := stable_gap _ (turn (plane h θ) u j) hd
    (hu _ (Real.abs_sin_le_one θ)) (hu _ (Real.abs_cos_le_one θ))
  rw [turned_sub, moved_sub]
  dsimp only
  rw [moved_rot_first, moved_rot_second]
  refine ⟨hv.1,hv.2,?_⟩
  intro k ht' hj
  rw [turned_other _ _ _ ht' hj, moved_other _ _ _ hj, Complex.ofReal_im]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Seam
end
