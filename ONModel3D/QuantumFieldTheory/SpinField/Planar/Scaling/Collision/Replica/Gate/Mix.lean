module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Gate.Mix.Transfer

/-! First connection from a fixed group in the presence of an arbitrary
signed vertical dose. A neutral group can be detached at the cost of
two orientations of the crossing. An excess of negative legs forces a
crossing in the original orientation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Gate

open NonGaussian.Bridge Sector
open Truncate (bare transfer_bare)
open Collision.Group (total cross cross_nonneg)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Graph I E)

private theorem neutral_sheet (p n x y : I → ℕ) (he : total x = total y) :
    |residual g 1 (p+x) (n+y) - residual g 1 x y * residual g 1 p n| ≤
      cross g 1 p n x y + cross g 1 p n y x := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith only [Group.reverse g p n he, cross_nonneg g 1 p n x y]
  · linarith only [Group.balanced g (p := p) (n := n) zero_le_one he, cross_nonneg g 1 p n y x]

theorem neutral (v : I → ℝ) (p n s t x y : I → ℕ) (he : total x = total y) :
    |counted g v (p+x) (n+y) s t - counted g v p n s t * residual g 1 x y| ≤
      flux g |v| x y (counted g |v|) p n s t + flux g |v| y x (counted g |v|) p n s t := by
  have h := transfer_bare g v
  have ha := transfer_sub (transfer_shift h x y) (h.mul (residual g 1 x y))
  have hb := (transfer_flux g |v| x y).add (transfer_flux g |v| y x)
  rw [mul_comm (counted g v p n s t)]
  refine abs_transfer ha hb ?_ p n s t
  intro P N S T
  change |bare g (P+x) (N+y) S T - residual g 1 x y * bare g P N S T| ≤
    flux g 0 x y (bare g) P N S T + flux g 0 y x (bare g) P N S T
  rw [flux_bare, flux_bare, bare, bare, ← mul_assoc, ← sub_mul, abs_mul,
    abs_of_nonneg (residual_nonneg g 1 S T), ← add_mul]
  exact mul_le_mul_of_nonneg_right (neutral_sheet g P N x y he) (residual_nonneg ..)

theorem excess (v : I → ℝ) (p n s t x y : I → ℕ) (he : total x < total y) :
    |counted g v (p+x) (n+y) s t| ≤ flux g |v| x y (counted g |v|) p n s t := by
  refine abs_transfer (transfer_shift (transfer_bare g v) x y) (transfer_flux g |v| x y)
    ?_ p n s t
  intro P N S T
  have hr := Group.separate g (a := N) (b := P) he
  rw [Group.cross_comm, residual_comm, add_comm x P, add_comm y N] at hr
  rw [flux_bare, shift, bare, abs_of_nonneg (mul_nonneg (residual_nonneg ..) (residual_nonneg ..))]
  exact mul_le_mul_of_nonneg_right hr (residual_nonneg ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Gate
