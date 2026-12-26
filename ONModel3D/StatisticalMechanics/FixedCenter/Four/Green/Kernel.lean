module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Green.Precision

/-! Simultaneous factorization of the two Green matrices. The column
index is the original vertex set, so no limiting family of columns is
needed in the Gaussian insertion inequality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Green

open Finset

open Matrix
open scoped Matrix.Norms.L2Operator

variable {V κ : Type} [Fintype V] [Fintype κ] [DecidableEq V] [DecidableEq κ]
  {J : V → V → ℝ} {d : V → ℝ} {B : V → Matrix κ κ ℝ} {r : ℝ}

theorem roots (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y)
    (hd : ∀ x, ∑ y, J x y < d x) (hB : ∀ x, (B x).PosSemidef) :
    ∃ (A : Matrix V V ℝ) (H : Matrix V V (Matrix κ κ ℝ)),
      Dominates A H ∧ A.IsHermitian ∧ H.IsHermitian ∧
      A * A * scalarForm J d = 1 ∧ H * H * blockForm J d B = 1 := by
  obtain ⟨r,hr,hrd⟩ := exists_scale d B
  have hrd' (x : V) : d x ≤ r := (le_add_of_nonneg_right (norm_nonneg (B x))).trans (hrd x)
  have ht := transfer_small hJ0 hd hr hrd'
  have hm := lifted_le hJ0 hB hr hrd
  have hb := hm.small ht
  refine ⟨root r (transfer J d r), root r (lifted J d B r),
    hm.root (unit_le κ) ht r, hermitian_root (transfer_symm hJ d r) r,
    hermitian_root (lifted_symm hJ d hB r) r, ?_, ?_⟩
  · exact root_inverse hr ht (scalar_precision J d hr)
  · exact root_inverse hr hb (block_precision J d B hr)

variable {A : Matrix V V ℝ} {H : Matrix V V (Matrix κ κ ℝ)}

omit [Fintype V] [Fintype κ] [DecidableEq V] [DecidableEq κ] in
theorem symmetric_entries (hH : H.IsHermitian) (i j : V) (k l : κ) :
    H i j k l = H j i l k := by
  have he := congrArg (fun M => M i j) hH.eq
  change star (H j i) = H i j at he
  rw [← he, Matrix.star_eq_conjTranspose, conjTranspose_apply, star_trivial]

omit [DecidableEq V] [DecidableEq κ] in
theorem gram_symm (hH : H.IsHermitian) (i j : V) (k l : κ) :
    (H * H) i j k l = (H * H) j i l k :=
  symmetric_entries (by rw [Matrix.IsHermitian, conjTranspose_mul, hH.eq]) i j k l

omit [DecidableEq V] [DecidableEq κ] in
theorem gram_entry (hH : H.IsHermitian) (i j : V) (k l : κ) :
    (H * H) i j k l = ∑ a, ∑ m, H i a k m * H j a l m := by
  rw [Matrix.mul_apply, Matrix.sum_apply]
  refine sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_apply]
  exact sum_congr rfl fun m _ => congrArg (H i a k m * ·) (symmetric_entries hH a j m l)

omit [DecidableEq V] [DecidableEq κ] in
theorem gram_scalar (hA : A.IsHermitian) (i j : V) :
    (A * A) i j = ∑ l, A i l * A j l := by
  rw [Matrix.mul_apply]
  refine sum_congr rfl fun l _ => ?_
  have he : A j l = A l j := by
    have he := congrArg (fun M => M l j) hA.eq
    simpa only [conjTranspose_apply, star_trivial] using he
  rw [he]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Green
end
