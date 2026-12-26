module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Green.Solve

/-! The covariance pair required by the Wick moment comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Green

open Finset

open Matrix
open scoped Matrix.Norms.L2Operator

variable {V κ : Type} [Fintype V] [Fintype κ] [DecidableEq V] [DecidableEq κ]
  {J : V → V → ℝ} {d : V → ℝ} {B : V → Matrix κ κ ℝ} {r : ℝ}

theorem factor (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y)
    (hd : ∀ x, ∑ y, J x y < d x) (hB : ∀ x, (B x).PosSemidef) :
    ∃ (G : V × κ → V × κ → ℝ) (C : V → V → ℝ)
      (H : V → V → Matrix κ κ ℝ) (A : V → V → ℝ),
      (∀ u w : V × κ → ℝ, (∀ x k, d x * u (x,k) + (∑ l, B x k l * u (x,l)) -
        ∑ y, J x y * u (y,k) = w (x,k)) → ∀ x, u x = ∑ y, G x y * w y) ∧
      (∀ u w : V → ℝ, (∀ x, d x * u x - ∑ y, J x y * u y = w x) →
        ∀ x, u x = ∑ y, C x y * w y) ∧
      (∀ x y, G x y = G y x) ∧ (∀ i j, C i j = C j i) ∧
      (∀ i l, 0 ≤ A i l) ∧
      (∀ i l (f : κ → ℝ), ∑ k, (∑ j, H i l k j * f j)^2 ≤ A i l ^ 2 * ∑ j, (f j)^2) ∧
      (∀ x y, G x y = ∑ l, ∑ m, H x.1 l x.2 m * H y.1 l y.2 m) ∧
      (∀ i j, C i j = ∑ l, A i l * A j l) := by
  obtain ⟨A,H,h,hA,hH,ha,hh⟩ := roots hJ hJ0 hd hB
  refine ⟨fun x y => (H*H) x.1 y.1 x.2 y.2, fun i j => (A*A) i j, H, A,
    solve_block hh, solve_scalar ha, fun x y => gram_symm hH x.1 y.1 x.2 y.2,
    fun i j => ?_, h.nonneg, fun i l => bound_vector (h i l),
    fun x y => gram_entry hH x.1 y.1 x.2 y.2, gram_scalar hA⟩
  refine (gram_scalar hA i j).trans (Eq.trans ?_ (gram_scalar hA j i).symm)
  exact sum_congr rfl fun _ _ => mul_comm _ _

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Green
end
