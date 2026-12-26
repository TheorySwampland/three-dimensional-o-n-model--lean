module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Gate.Definition

/-! Summing the marked crossing. The mark can hit an old positive leg
or a positive leg supplied by the vertical exponential. The latter
leaves its conjugate leg on the other sheet. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Gate

open NonGaussian.Bridge Sector
open Truncate (Table Transfer Converges bare cutP lift lift_finsetSum transfer_bare)

variable {I E : Type} [Fintype I] {v : I → ℝ} {F G A B : Table I}

private theorem transfer_sum {J : Type} [Fintype J] {U V : J → Table I}
    (h : ∀ i, Transfer v (U i) (V i)) :
    Transfer v (fun p n s t => ∑ i, U i p n s t) (fun p n s t => ∑ i, V i p n s t) := by
  have hc (i : J) (_ : i ∈ Finset.univ) := (h i).conv
  refine ⟨Converges.finsetSum Finset.univ U hc, ?_⟩
  rw [lift_finsetSum Finset.univ U hc]
  funext p n s t
  exact Finset.sum_congr rfl fun i _ => by rw [(h i).eq]

theorem transfer_shift (h : Transfer v F G) (x y : I → ℕ) :
    Transfer v (shift x y F) (shift x y G) := by
  unfold shift
  simpa only [add_zero] using h.shift x y 0 0

theorem transfer_sub (h : Transfer v F A) (k : Transfer v G B) :
    Transfer v (F - G) (A - B) := by
  refine ⟨fun p n s t => (h.conv p n s t).sub (k.conv p n s t), ?_⟩
  funext p n s t
  refine (Group.mix_sub (h.conv p n s t) (k.conv p n s t)).trans ?_
  change lift v F p n s t - lift v G p n s t = _
  rw [h.eq, k.eq]
  rfl

theorem abs_transfer (h : Transfer v F A) (k : Transfer |v| G B)
    (hle : ∀ p n s t, |F p n s t| ≤ G p n s t) (p n s t : I → ℕ) :
    |A p n s t| ≤ B p n s t := by
  rw [← h.eq, ← k.eq]
  exact Group.abs_mix_le_of_le (k.conv p n s t) (fun _ _ => hle _ _ _ _)

variable [Fintype E] [DecidableEq I] (g : Graph I E)

theorem flux_bare (p n s t x y : I → ℕ) :
    flux g 0 x y (bare g) p n s t = Group.cross g 1 p n x y * residual g 1 s t := by
  simp only [flux, cutP, shift, bare, Pi.zero_apply, zero_mul, add_zero, Finset.mul_sum,
    Group.cross, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ac_rfl

theorem transfer_flux (v : I → ℝ) (x y : I → ℕ) :
    Transfer v (flux g 0 x y (bare g)) (flux g v x y (counted g v)) :=
  transfer_sum (U := fun j p n s t => (y j : ℝ) *
      cutP g 0 j (shift x (y - Pi.single j 1) (bare g)) p n s t)
    (V := fun j p n s t => (y j : ℝ) *
      cutP g v j (shift x (y - Pi.single j 1) (counted g v)) p n s t)
    fun j => ((transfer_shift (transfer_bare g v) x (y - Pi.single j 1)).cutP g j).mul (y j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Gate
