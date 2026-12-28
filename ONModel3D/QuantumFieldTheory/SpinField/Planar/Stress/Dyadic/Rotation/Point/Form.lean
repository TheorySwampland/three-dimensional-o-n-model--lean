module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Quadratic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Window.Definition

/-!
# Tangential shear and planar projections

The shear preserves each original time gap. Its size and the size
of its inverse are controlled in the two coordinates of the rotation,
regardless of the remaining coordinate.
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

def projection (t j : Fin 3) (u : Point 2) := length (u t) (u j)

def Gap (t j : Fin 3) (ε : ℝ) (x : Config 2 n) : Prop :=
  ∀ i k, i ≠ k → ε ≤ projection t j (x i - x k)

def Regular (t j : Fin 3) (γ : ℝ) (x : Config 2 n) : Prop :=
  ∀ i k, γ * projection t j (x i - x k) ≤ |x i t - x k t|

def dot (t j : Fin 3) (u v : Point 2) := u t * v t + u j * v j

def Good (t j : Fin 3) (γ : ℝ) (x : Config 2 n) : Prop :=
  ∀ i k a b, 20 * γ * (projection t j (x i - x k) * projection t j (x a - x b)) ≤
    |dot t j (x i - x k) (x a - x b)|

def slide (t j : Fin 3) (s : ℝ) (u : Point 2) : Point 2 :=
  fun i => if i = j then u j + s * u t else u i

variable {s : ℝ}

theorem projection_nonneg (t j : Fin 3) (u : Point 2) : 0 ≤ projection t j u :=
  length_nonneg _ _

theorem projection_first (t j : Fin 3) (u : Point 2) : |u t| ≤ projection t j u :=
  length_first _ _

theorem projection_second (t j : Fin 3) (u : Point 2) : |u j| ≤ projection t j u :=
  length_second _ _

theorem slide_sub (t j : Fin 3) (s : ℝ) (u v : Point 2) :
    slide t j s (u-v) = slide t j s u - slide t j s v := by
  funext i
  simp only [slide, Pi.sub_apply]
  split <;> ring

@[simp] theorem slide_zero (t j : Fin 3) (u : Point 2) : slide t j 0 u = u := by
  funext i
  by_cases h : i = j <;> simp [slide, h]

theorem slide_first (h : t ≠ j) (s : ℝ) (u : Point 2) : slide t j s u t = u t :=
  ite_eq_right h

theorem slide_second (t j : Fin 3) (s : ℝ) (u : Point 2) :
    slide t j s u j = u j + s * u t := ite_eq_left rfl

theorem slide_inverse (h : t ≠ j) (s : ℝ) (u : Point 2) :
    slide t j (-s) (slide t j s u) = u := by
  funext i
  by_cases hi : i = j
  · rw [hi, slide_second, slide_second, slide_first h, neg_mul, add_neg_cancel_right]
  · simp only [slide, ite_eq_right hi]

theorem projection_slide (h : t ≠ j) (hs : |s| ≤ 1/4) (u : Point 2) :
    projection t j (slide t j s u) ≤ 5/4 * projection t j u := by
  let L := projection t j u
  have hl : 0 ≤ L := projection_nonneg ..
  have hd : |s * u t| ≤ 1/4 * L := by
    rw [abs_mul]
    exact mul_le_mul hs (projection_first _ _ _) (abs_nonneg _) (by norm_num)
  have hm : u j * (s * u t) ≤ L * (1/4 * L) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (projection_second _ _ _) hd (abs_nonneg _) hl
  have ht : (s * u t)^2 ≤ (1/4 * L)^2 := sq_le_sq.mpr (hd.trans (le_abs_self _))
  have hL : L^2 = (u t)^2 + (u j)^2 := length_sq _ _
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) hl)
  rw [projection, length_sq, slide_first h, slide_second]
  change (u t)^2 + (u j + s * u t)^2 ≤ (5/4 * L)^2
  linarith only [hL, ht, hm]

theorem Gap.slide (hg : Gap t j ε x) (h : t ≠ j) (hs : |s| ≤ 1/4) :
    Gap t j (ε/2) (Shear.slide t j s ∘ x) := by
  intro i k hik
  rw [Function.comp_apply, Function.comp_apply, ← slide_sub]
  have hl := projection_slide h (show |-s| ≤ 1/4 by rwa [abs_neg])
    (Shear.slide t j s (x i - x k))
  rw [slide_inverse h] at hl
  linarith only [hg i k hik, hl, projection_nonneg t j (x i - x k)]

theorem Regular.slide (hg : Regular t j γ x) (h : t ≠ j) (hs : |s| ≤ 1/4) (hγ : 0 ≤ γ) :
    Regular t j (γ/2) (Shear.slide t j s ∘ x) := by
  intro i k
  rw [Function.comp_apply, Function.comp_apply, ← slide_sub, slide_first h, slide_first h]
  linarith only [hg i k, mul_le_mul_of_nonneg_left (projection_slide h hs (x i - x k)) hγ,
    abs_nonneg (x i t - x k t)]

end Shear

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation
end
