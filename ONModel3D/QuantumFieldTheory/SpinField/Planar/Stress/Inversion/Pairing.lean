module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.Modulus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Split
import UniqueCFT.Conformal.Kelvin.Test

/-! Inversion through the magnetic pair at the first slot. The product
of the endpoint weights is exactly absorbed by the magnetic two-point
normalization at the image half-width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology

namespace Inversion

open Filter Matrix Geometry ScalarStressKernel

variable {n : ℕ} {l : Fin n → Fin 2 ⊕ Tensor} {y : Config 2 n}
    {x u : Point 2} {h Δ B : ℝ} {G : ScalarStressKernel 2 (Fin 2)}

def reflected (l : Fin n → Fin 2 ⊕ Tensor) (y : Config 2 n) : Fin n → Fin 2 ⊕ Tensor :=
  fun i => transform (QFTInfra.CFT.reflection (y i)) (l i)

def factor (Δ : ℝ) (l : Fin n → Fin 2 ⊕ Tensor) (y : Config 2 n) : ℝ :=
  ∏ i, radius (y i) ^ (2 * dimension (fun _ => Δ) (l i))

/-- Single ordered word of the desired inversion identity. -/
def Inverts (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (l : Fin n → Fin 2 ⊕ Tensor) : Prop :=
  ∀ y : Config 2 n, Function.Injective y → (∀ i, y i ≠ 0) →
    G n (reflected l y) (inversion ∘ y) = factor Δ l y * G n l y

theorem factor_pair (Δ : ℝ) (l : Fin n → Fin 2 ⊕ Tensor) (y : Config 2 n)
    (x u : Point 2) (h : ℝ) (i : Fin 2) :
    factor Δ (Fin.cons (.inl i) (Fin.cons (.inl i) l))
      (Fin.cons (x + h • u) (Fin.cons (x - h • u) y)) =
      product x u h ^ (2 * Δ) * factor Δ l y := by
  rw [product, Real.mul_rpow (show 0 ≤ radius (x + h • u) from Real.sqrt_nonneg _)
    (show 0 ≤ radius (x - h • u) from Real.sqrt_nonneg _)]
  simp only [factor, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, dimension, mul_assoc]

theorem factor_tensor (Δ : ℝ) (l : Fin n → Fin 2 ⊕ Tensor) (y : Config 2 n)
    (x : Point 2) (A : Tensor) :
    factor Δ (Fin.cons (.inr A) l) (Fin.cons x y) = radius x ^ 6 * factor Δ l y := by
  norm_num [factor, Fin.prod_univ_succ, dimension]

theorem reflected_cons (a : Fin 2 ⊕ Tensor) (l : Fin n → Fin 2 ⊕ Tensor)
    (x : Point 2) (y : Config 2 n) :
    reflected (Fin.cons a l) (Fin.cons x y) =
      Fin.cons (transform (QFTInfra.CFT.reflection x) a) (reflected l y) := by
  funext i
  cases i using Fin.cases <;> simp [reflected]

theorem normalized_pair (ih : ∀ i : Fin 2, Inverts G Δ (Fin.cons (.inl i) (Fin.cons (.inl i) l)))
    (hu : radius u = 1) (hh : 0 < h)
    (hp : x + h • u ≠ 0) (hm : x - h • u ≠ 0) (hy : ∀ j, y j ≠ 0)
    (hd : Function.Injective (Fin.cons (x + h • u) (Fin.cons (x - h • u) y))) :
    pair G Δ (reflected l y) (inversion ∘ y) (center x u h) (orient x u h) (width x u h) =
      factor Δ l y * pair G Δ l y x u h := by
  have hn : ∀ j, (Fin.cons (x + h • u) (Fin.cons (x - h • u) y) : Config 2 (n + 2)) j ≠ 0 := by
    intro j
    cases j using Fin.cases with
    | zero => exact hp
    | succ j =>
      cases j using Fin.cases with
      | zero => exact hm
      | succ j => exact hy j
  have hP := product_pos hp hm
  have hw : (2 * width x u h) ^ (2 * Δ) * product x u h ^ (2 * Δ) = (2 * h) ^ (2 * Δ) := by
    have hw' : 0 < width x u h := div_pos hh hP
    rw [← Real.mul_rpow (by positivity) hP.le, mul_assoc, width, div_mul_cancel₀ _ hP.ne']
  simp only [pair, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he := ih i _ hd hn
  rw [reflected_cons, reflected_cons, Fin.comp_cons, Fin.comp_cons, factor_pair,
    endpoint_plus hu hp hm, endpoint_minus hu hp hm] at he
  simp only [transform] at he
  rw [he]
  rw [← hw]
  ring

/-- Test the actual image of the six-point stencil at the half-width of
the linearized inversion. -/
def moved (P : Pairing) (x : Point 2) (A : Tensor) (h : ℝ) : ℝ :=
  sample A (fun u => P (center x u h) (orient x u h) (width x u h)) /
    (2 * (h / radius x ^ 2)) ^ 3

private theorem cube_factor (a h b : ℝ) :
    a / (2 * (h / b ^ 2)) ^ 3 = b ^ 6 * (a / (2 * h) ^ 3) := by
  rw [← mul_div_assoc, div_pow, div_div_eq_mul_div]
  ring

theorem moved_pair (ih : ∀ i : Fin 2, Inverts G Δ (Fin.cons (.inl i) (Fin.cons (.inl i) l)))
    (hx : Function.Injective (Fin.cons x y)) (hx0 : x ≠ 0) (hy : ∀ j, y j ≠ 0)
    (A : Tensor) (B : ℝ) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ),
      charge Δ B * moved (pair G Δ (reflected l y) (inversion ∘ y)) x A h =
        radius x ^ 6 * factor Δ l y * splitStress G Δ B h A x l y := by
  have hne : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ k : Fin 3, ∀ s : Bool,
      x + h • faceDirection k s ≠ 0 ∧ x - h • faceDirection k s ≠ 0 :=
    eventually_all.mpr fun k => eventually_all.mpr fun s => eventually_ne hx0 (faceDirection k s)
  filter_upwards [self_mem_nhdsWithin, Splitting.eventually_injective hx, hne] with h hh hd hn
  change 0 < h at hh
  have he : sample A (fun u =>
        pair G Δ (reflected l y) (inversion ∘ y) (center x u h) (orient x u h) (width x u h)) =
      sample A (fun u => pair G Δ l y x u h * factor Δ l y) := by
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => ?_
    dsimp only
    rw [normalized_pair ih (faceDirection_unit k s) hh (hn k s).1 (hn k s).2 hy (hd k s),
      mul_comm (factor Δ l y)]
  rw [moved, he, sample_mul, cube_factor, splitStress_eq G Δ B hh, read]
  simp only [Matrix.one_mulVec]
  ring

theorem moved_error {P : Pairing} (ha : ∀ u, radius u = 1 → Along P x u) (A : Tensor) :
    Tendsto (fun h => moved P x A h - read P (inversion x) A (reflection x) (h / radius x ^ 2))
      (𝓝[>] 0) (𝓝 0) := by
  let F : ℝ → Point 2 → ℝ := fun h u => P (center x u h) (orient x u h) (width x u h)
  let H : ℝ → Point 2 → ℝ :=
    fun h u => P (inversion x) ((reflection x).mulVec u) (h / radius x ^ 2)
  have hm := (sample_tendsto A (F := fun h u => (F h u - H h u) / (2 * h) ^ 3)
    (f := fun _ => 0) ha).const_mul (radius x ^ 6)
  rw [sample_const, mul_zero] at hm
  apply hm.congr
  intro h
  change radius x ^ 6 * sample A (fun u => (F h u - H h u) / (2 * h) ^ 3) =
    sample A (F h) / (2 * (h / radius x ^ 2)) ^ 3 -
    sample A (H h) / (2 * (h / radius x ^ 2)) ^ 3
  rw [← sub_div, cube_factor, ← sample_sub A (F h) (H h)]
  simp only [div_eq_mul_inv, sample_mul]

theorem moved_limit {A : Tensor} (hs : HasPointSplitting G Δ B)
    (hx : Function.Injective (Fin.cons x y)) (hx0 : x ≠ 0)
    (hA : A.IsSymm) (hₐ : AngularAt (pair G Δ (reflected l y) (inversion ∘ y)) (inversion x))
    (hₑ : ∀ u, radius u = 1 → Along (pair G Δ (reflected l y) (inversion ∘ y)) x u) :
    Tendsto (fun h => charge Δ B * moved (pair G Δ (reflected l y) (inversion ∘ y)) x A h)
      (𝓝[>] 0) (𝓝 (G (n + 1)
        (Fin.cons (.inr (reflection x * A * (reflection x).transpose)) (reflected l y))
        (Fin.cons (inversion x) (inversion ∘ y)))) := by
  have hinj : Function.Injective (Fin.cons (inversion x) (inversion ∘ y)) := by
    rw [← Fin.comp_cons]
    exact (show Function.Injective (inversion (d := 2)) from
      UniqueCFT.Kelvin.inv_bijective.1).comp hx
  have hr := (rotated_limit hs (reflected l y) (inversion ∘ y) (inversion x) hinj hₐ hA
    (reflection_orthogonal hx0)).comp (halfWidth_tendsto hx0)
  have he := (moved_error hₑ A).const_mul (charge Δ B)
  rw [mul_zero] at he
  have hlim := he.add hr
  rw [zero_add] at hlim
  apply hlim.congr
  intro h
  simp only [Function.comp_apply, mul_sub, sub_add_cancel]

end Inversion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
