module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Oblique.Regular
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Oblique.Diagonal
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick.Expand

/-! The defect of the second variation in the oblique record expansion
is twice the marked matrix with the diagonal correction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Oblique

variable {V T : Type} [Fintype V] [DecidableEq V] [DecidableEq T] {N : ℕ+}
  {J : V → V → ℝ} {h : V → SpinSpace N} {g : (V → SpinSpace N) → ℝ} {b c : Fin N}

theorem defect_expand (hJ : ∀ i j, J i j = J j i) (hJ0 : ∀ i j, 0 ≤ J i j)
    (hs : ContDiff ℝ 1 g) (hf : Pair.Flat b g) (hz : ∀ i, h i b = 0) (hbc : b ≠ c)
    (ℓ : T → V) (S : Finset T) (x d v : S → ℝ) (w : V → ℝ) :
    let f := Oblique.test g ℓ c S x
    let α (i : S) (y : V → SpinSpace N) := (x i - y (ℓ i) c) * v i - d i
    Wick.defect J h b w (fun y => f y * (Oblique.D ℓ b c S x d v y ^ 2 - Oblique.R ℓ b S v y)) =
      2 * (∑ i : S, ∑ j : S, Bridge.M J h
        (fun y => f y * (α i y * α j y - if i = j then v i ^ 2 else 0)) b w (ℓ i) (ℓ j)) := by
  intro f α
  let F (i j : S) (y : V → SpinSpace N) :=
    f y * (α i y * α j y - if i = j then v i ^ 2 else 0)
  let G (i j : S) (y : V → SpinSpace N) := F i j y * y (ℓ i) b * y (ℓ j) b
  have hα (i : S) : ContDiff ℝ 1 (α i) :=
    ((contDiff_const.sub (Pair.smooth (ℓ i) c)).mul contDiff_const).sub contDiff_const
  have hF (i j) : ContDiff ℝ 1 (F i j) :=
    (smooth_test hs ℓ c S x).mul (((hα i).mul (hα j)).sub contDiff_const)
  have h0 (i j) : Pair.Flat b (F i j) :=
    (flat_test hf hbc ℓ S x).mul (flat_observation hbc ℓ (fun Y =>
      ((x i - Y i) * v i - d i) * ((x j - Y j) * v j - d j) - if i = j then v i ^ 2 else 0))
  have hG (i j) : Continuous (G i j) :=
    Pair.continuous_pair (hF i j).continuous (ℓ i) (ℓ j) b
  have he : (fun y => f y * (D ℓ b c S x d v y ^ 2 - R ℓ b S v y)) =
      fun y => ∑ i : S, ∑ j : S, G i j y := funext (score_square f ℓ b c S x d v)
  have hl := Wick.defect_lens (h := h) hJ0 b w
  rw [he, hl.sum _ (u := fun i y => ∑ j : S, G i j y)
    (fun i => continuous_finsetSum _ fun j _ => hG i j), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hl.sum _ (hG i), Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Wick.defect_pair hJ (hF i j) (h0 i j) hz w (ℓ i) (ℓ j)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Oblique
end
