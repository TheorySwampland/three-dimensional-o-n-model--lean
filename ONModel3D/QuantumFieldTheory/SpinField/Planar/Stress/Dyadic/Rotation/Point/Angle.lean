module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Form
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# A common intermediate angle

Choose the tangent of the angle on a real grid. Each difference
excludes at most one grid point. This yields a time component at
least N⁻³ times the length of every projected difference.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation

open Filter Set Metric
open scoped Topology

namespace Shear

open QFTInfra.Foundation
open Grid (turn)

variable {t j : Fin 3} {n : ℕ} {N r γ ε : ℝ} {x : Config 2 n}

def rotate (h : t ≠ j) (θ : ℝ) (x : Config 2 n) := turn (plane h θ) ∘ x

theorem turn_other (h : t ≠ j) (θ : ℝ) (u : Point 2) {i : Fin 3}
    (hi : i ≠ t) (hi' : i ≠ j) : turn (plane h θ) u i = u i := by
  rw [turn_plane]
  change (if i = t then _ else if i = j then _ else u i) = u i
  rw [ite_eq_right hi, ite_eq_right hi']

theorem rotate_add (h : t ≠ j) (a b : ℝ) (x : Config 2 n) :
    rotate h a (rotate h b x) = rotate h (a+b) x := by
  funext k i
  simp only [rotate, Function.comp_apply]
  by_cases hi : i = t
  · rw [hi, turn_plane_first, turn_plane_first, turn_plane_second, turn_plane_first,
      Real.cos_add, Real.sin_add]
    ring
  by_cases hi' : i = j
  · rw [hi', turn_plane_second, turn_plane_second, turn_plane_first, turn_plane_second,
      Real.cos_add, Real.sin_add]
    ring
  simp only [turn_other h _ _ hi hi']

theorem projection_turn (h : t ≠ j) (θ : ℝ) (u : Point 2) :
    projection t j (turn (plane h θ) u) = projection t j u := by
  apply (sq_eq_sq₀ (projection_nonneg ..) (projection_nonneg ..)).mp
  rw [projection, projection, length_sq, length_sq, turn_plane_first, turn_plane_second]
  linear_combination ((u t)^2 + (u j)^2) * Real.sin_sq_add_cos_sq θ

theorem Gap.rotate (hg : Gap t j ε x) (h : t ≠ j) (θ : ℝ) :
    Gap t j ε (Shear.rotate h θ x) := by
  intro i k hik
  simp only [Shear.rotate, Function.comp_apply, ← Grid.turn_sub, projection_turn]
  exact hg i k hik

theorem gap_of_separated (j : Fin 3) (hg : Separated t ε x) : Gap t j ε x :=
  fun i k hik => (hg i k hik).trans (projection_first t j (x i - x k))

private theorem sparse_linear (hγ : 0 < γ) (hγ' : γ ≤ 1/8) (t x : ℝ) :
    Sparse (16 * γ) (fun a => 2 * γ * length t x ≤ |t + a*x|) := by
  intro a ha b _ _ _ hab _ _ h₁ h₂ _
  let L := length t x
  have hL : 0 ≤ L := length_nonneg ..
  have hs : 16 * γ * |x| < 2 * γ * L + 2 * γ * L := by
    refine (mul_le_mul_of_nonneg_right hab (abs_nonneg _)).trans_lt ?_
    rw [← abs_mul, show (a-b)*x = (t+a*x) - (t+b*x) by ring]
    exact (abs_sub _ _).trans_lt (add_lt_add (not_le.mp h₁) (not_le.mp h₂))
  have hx : |x| < L/4 := by
    apply lt_of_mul_lt_mul_left _ hγ.le
    linarith only [hs]
  have ht : |t| < L/2 := by
    have ha' : |a*x| ≤ |x| := by
      rw [abs_mul, abs_of_nonneg ha.1]
      exact mul_le_of_le_one_left (abs_nonneg _) ha.2
    have he := abs_sub (t + a*x) (a*x)
    rw [add_sub_cancel_right] at he
    linarith only [he, ha', hx, not_le.mp h₁, mul_le_mul_of_nonneg_right hγ' hL]
  have hm : L ≤ |t| + |x| := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [show L ^ 2 = t^2 + x^2 from length_sq .., add_sq, sq_abs, sq_abs]
    linarith only [mul_nonneg (abs_nonneg t) (abs_nonneg x)]
  linarith only [hx, ht, hm, hL]

private theorem arctan_regular (h : t ≠ j) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hγ : 0 < γ) (hs : ∀ i k, 2 * γ * projection t j (x i - x k) ≤
      |(x i - x k) t + a * (x i - x k) j|) : Regular t j γ (rotate h (Real.arctan a) x) := by
  have hd : 0 < Real.sqrt (1 + a^2) := by positivity
  have hu : Real.sqrt (1 + a^2) ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [pow_le_one₀ (n := 2) ha.1 ha.2]⟩
  intro i k
  rw [rotate, Function.comp_apply, Function.comp_apply, ← Grid.turn_sub, projection_turn,
    ← Pi.sub_apply, ← Grid.turn_sub, turn_plane_first, Real.cos_arctan, Real.sin_arctan,
    div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, ← add_div, abs_div, abs_of_pos hd,
    le_div_iff₀ hd]
  exact (mul_le_mul_of_nonneg_left hu
    (mul_nonneg hγ.le (projection_nonneg ..))).trans ((by ring : _ = 2 * γ *
      projection t j (x i - x k)).trans_le (hs i k))

theorem intermediate (h : t ≠ j) (hN : 2000 ≤ N) (hn : (n : ℝ) ≤ 2*N) (x : Config 2 n) :
    ∃ β : ℝ, Regular t j (N^3)⁻¹ (rotate h β x) := by
  let E (i : Fin n × Fin n) (a : ℝ) :=
    2 * (N^3)⁻¹ * projection t j (x i.1 - x i.2) ≤
      |(x i.1 - x i.2) t + a * (x i.1 - x i.2) j|
  have hp : 0 < N := by linarith only [hN]
  have hγ : (N^3)⁻¹ ≤ 1/8 := by
    rw [inv_eq_one_div, one_div_le_one_div (by positivity) (by norm_num : (0 : ℝ) < 8)]
    exact (show 8 ≤ N by linarith only [hN]).trans
      (le_self_pow₀ (by linarith only [hN]) (by decide : 3 ≠ 0))
  have hs (i) : Sparse (16 * (N^3)⁻¹) (E i) := sparse_linear (by positivity) hγ _ _
  have hw : (Fintype.card (Fin n × Fin n) : ℝ) * 2 * (16 * (N^3)⁻¹) ≤ 1/2 := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    calc
      _ ≤ (2*N * (2*N)) * 2 * (16 * (N^3)⁻¹) := by gcongr
      _ = 128 / N := by field_simp; ring
      _ ≤ 1/2 := by rw [div_le_div_iff₀ hp (by norm_num : (0:ℝ)<2)]; linarith only [hN]
  obtain ⟨a, ha, he, _⟩ := cover_of_sparse (d := 0) E (by positivity) hs hw
    (by norm_num) 0 (left_mem_Icc.mpr zero_le_one)
  exact ⟨Real.arctan a, arctan_regular h ha (by positivity) (fun i k => he (i,k))⟩

end Shear

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation
end
