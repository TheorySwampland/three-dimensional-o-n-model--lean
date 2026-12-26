module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick.Variation
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Oblique.Expand
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Noise.Single

/-! Second-order comparison on the Gaussian record. Perturb the observed linear form directly, leaving its variance fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick

open Finset
variable {V T : Type} [Fintype V] [DecidableEq V] [DecidableEq T] {N : ℕ+}
  {J : V → V → ℝ} {h : V → SpinSpace N} {B : V → Matrix (Fin N) (Fin N) ℝ}
  {w : V → ℝ} {g : (V → SpinSpace N) → ℝ} {b c : Fin N} {C : ℝ}
theorem test_le (hJ : ∀ i j, J i j = J j i) (hJ0 : ∀ i j, 0 ≤ J i j)
    (hB : ∀ i, (B i).PosSemidef) (hg : ∀ y, g y = C * weight B y) (hC : 0 < C)
    (hs : ContDiff ℝ 1 g) (hf : Pair.Flat b g) (hz : ∀ i, h i b = 0)
    (hw : ∀ i, 0 ≤ w i) (hbc : b ≠ c)
    (ℓ : T → V) (S : Finset T) (x d v : S → ℝ) :
    let f := Oblique.test g ℓ c S x
    let α (i : S) (y : V → SpinSpace N) := (x i - y (ℓ i) c) * v i - d i
    mass J h f 1 * (∑ i : S, ∑ j : S, Bridge.M J h
      (fun y => f y * (α i y * α j y - if i = j then v i ^ 2 else 0)) b w (ℓ i) (ℓ j)) ≤
      (first J h b w (fun y => f y * Oblique.D ℓ b c S x d v y)) ^ 2 := by
  intro f α
  have hc : ContDiff ℝ 1 f := Oblique.smooth_test hs ℓ c S x
  have hp (y) : 0 < f y := by
    unfold f Oblique.test
    rw [hg]
    exact mul_pos (mul_pos hC (weight_pos B y)) (Noise.phi_pos _ _ _)
  have ht := quadratic hJ hJ0 hc hp (Oblique.flat_test hf hbc ℓ S x) hz hw
    (Oblique.continuous_D ℓ b c S x d v) (Oblique.continuous_R ℓ b S v)
    (Oblique.exists_weight hB hg ℓ b c S x d v)
  have he := Oblique.defect_expand hJ hJ0 hs hf hz hbc ℓ S x d v w
  dsimp only at he
  unfold f at ht
  rw [he, mul_left_comm] at ht
  exact le_of_mul_le_mul_left ht (by norm_num)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick
end
