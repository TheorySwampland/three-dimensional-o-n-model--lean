module

public import ONModel3D.StatisticalMechanics.Susceptibility.Fold.Face
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop.Split.Product

/-! The product of the twelve admissible masks bounds the retained cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Fold

open QuantumFieldTheory.SpinField
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge.Prediction (Side)
open Planar.Scaling.Endpoint
open Planar.IntegerCharge.Growth.Stop (sink)
open Directional (adjacent)
open Mask (ν G pair)

open Planar.IntegerCharge.Growth.Stop (depth)
open Planar.IntegerCharge.Growth.Stop.Split (product)

variable {R : ℕ} {S : Finset Site}

/-- Recombine the shallow and deep losses from the product construction.
Only the origin and neighbors of retained vertices are tested here. -/
theorem product_cut (d : ℝ)
    (hd : ∀ T : Site → ℝ, 0 ≤ T → T ≤ 1 → (∀ y, y ∉ box R → T y = 0) →
      d ≤ G (sink R) * (1 - T 0) + ∑ x ∈ box R ∩ S, ∑ y ∈ adjacent x,
        inside R T x * (1 - T y) * G (sink R - y))
    (t u : Side → Site → ℝ) (ht : ∀ e, Admissible R e (t e)) (hu : ∀ e, Admissible R e (u e)) :
    d ≤ ∑ e, loss R S (t e) (u e) := by
  obtain ⟨T,s,η,h₀,h₁,hout,_,_,hz,hη,hfail,htu,hsh,hde⟩ :=
    product (l := 0) (by simp) t u ht hu
  have hl (y : Site) (hy : y = 0 ∨ ∃ x ∈ box R, y ∈ adjacent x) :
      1 - T y ≤ ∑ e, (1 - t e y + (1 - u e y)) := by
    let w (e : Side) := 1 - t e y + (1 - u e y)
    have hw (e) : 0 ≤ w e :=
      add_nonneg (sub_nonneg.mpr ((ht e).2.1 y)) (sub_nonneg.mpr ((hu e).2.1 y))
    have h₁' : s y ≤ ∑ e, if depth R e y ≤ 0 then w e else 0 := by
      rcases hy with he | ⟨x,hx,hxy⟩
      · rw [he,hz]
        exact Finset.sum_nonneg fun e _ => ite_nonneg (hw e) le_rfl
      · exact hsh x hx y hxy
    have h₂' : η y ≤ ∑ e, if 0 < depth R e y then w e else 0 := by
      by_cases h : y ∈ box R
      · exact (hde _ h).le
      · rw [hη _ h]
        exact Finset.sum_nonneg fun e _ => ite_nonneg (hw e) le_rfl
    refine (hfail y).trans ((add_le_add h₁' h₂').trans_eq ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rcases le_or_gt (depth R e y) 0 with he | he
    · rw [ite_eq_left he, ite_eq_right he.not_gt, add_zero]
    · rw [ite_eq_right he.not_ge, ite_eq_left he, zero_add]
  refine (hd T h₀ h₁ hout).trans ?_
  unfold loss
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  refine add_le_add (mul_le_mul_of_nonneg_left (hl 0 (.inl rfl)) (G_nonneg _)) ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset Side))]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y hy => ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (G_nonneg _)
  have hxy := hl y (.inr ⟨x, (Finset.mem_inter.mp hx).1, hy⟩)
  refine (mul_le_mul_of_nonneg_left hxy (inside_nonneg R T x)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [mul_add, add_comm, mul_comm _ (1 - t e y)]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (inside_mono R (htu e).1 x) (sub_nonneg.mpr ((hu e).2.1 y)))
    (mul_le_mul_of_nonneg_left (inside_mono R (htu e).2 x) (sub_nonneg.mpr ((ht e).2.1 y)))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Fold
end
