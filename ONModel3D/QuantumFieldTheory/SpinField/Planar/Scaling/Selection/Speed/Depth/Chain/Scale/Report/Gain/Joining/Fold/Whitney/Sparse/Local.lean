module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Sparse.Positive

/-! The price of the reference marginal comes only from the negative part and the added floor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Transfer

open Finset WordJet
open Magnetic.Word.Switch (Record error loss Bound)
open scoped Classical

variable {Y I J Ω : Type} [Fintype Y] [Fintype I] [Fintype J] [Fintype Ω]
    {δ T K : ℝ} {d : ℕ}

variable {p q : Record Y I J} {b : Y → ℝ} {c : Y × I → ℝ}

theorem local_bound (hd : 1 ≤ d) (hδ : 0 < δ)
    (ho : ∑ x, q.fresh x = 1)
    (hr : ∑ x, q.fresh x * loss d (c x)^2 ≤ δ) :
    gap (positive q c hδ).fresh (mass q.fresh c) ≤ δ+δ := by
  have he : ∑ x, q.fresh x * δ = δ := by rw [← sum_mul,ho,one_mul]
  refine le_trans ?_ (add_le_add hr he.le)
  rw [gap,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  change |q.fresh x * (|c x|+δ) - q.fresh x * c x| ≤ _
  rw [← mul_sub,abs_mul,abs_of_nonneg (q.fresh_nonneg _),← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (q.fresh_nonneg _)
  rw [abs_of_nonneg (sub_nonneg.mpr ((le_abs_self _).trans (le_add_of_nonneg_right hδ.le)))]
  linarith only [negative hd (c x)]

theorem bottom_bound (he : ∀ y, ∑ i, q.fresh (y,i) * c (y,i) = q.base y * b y) :
    gap p.base (mass q.base b) ≤ gap p.fresh (mass q.fresh c) := by
  rw [gap,gap,Fintype.sum_prod_type]
  refine sum_le_sum fun y _ => ?_
  rw [mass,← he,← p.bottom,← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Transfer
end
