module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Output

/-! Equivariance of the old kernel leaves the source term unchanged.
The other two terms of the transfer identity are conjugated together. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry

open Finset
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3 digit)
open scoped Classical

variable {A E : Type} [Fintype A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m r : ℕ} (β : Group3 →* Equiv.Perm A) (R : Group3 → E →L[ℝ] E)
    (P : Adjustment A E m r) (T : Children A E m → A → E)
    (K : Word A m → A → ℝ) (V : Children A E m)
    (D : Word A m → ℝ) (H : ↥(box m) → Word A m → ℝ) (L : E →L[ℝ] ℝ)

def Equation :=
  ∀ a, (∑ i, ∑ w, H i w * K w a) + ∑ w, D w * apply P V w a = L (T V a)

theorem conjugate (g : Group3) (hk : Equivariant β K)
    (h : Equation P T K (move β R g V) (D ∘ (pull β g m).symm)
      (fun i => H (digit g.1 m i) ∘ (pull β g m).symm) (L.comp (R g⁻¹))) (a : A) :
    (∑ i, ∑ w, H i w * K w a) +
      ∑ w, D w * apply P (move β R g V) (pull β g m w) ((β g).symm a) =
      L (R g⁻¹ (T (move β R g V) ((β g).symm a))) := by
  refine Eq.trans ?_ (h ((β g).symm a))
  refine congrArg₂ (· + ·) ?_ (Fintype.sum_equiv (pull β g m) _ _ fun w =>
    by rw [Function.comp_apply,Equiv.symm_apply_apply])
  symm
  refine Fintype.sum_equiv (digit g.1 m) _ _ fun i => ?_
  symm
  refine Fintype.sum_equiv (pull β g m) _ _ fun w => ?_
  dsimp only [Function.comp_apply]
  rw [Equiv.symm_apply_apply,pull_apply,hk]

theorem transfer (hk : Equivariant β K)
    (h : ∀ g, Equation P T K (move β R g V) (D ∘ (pull β g m).symm)
      (fun i => H (digit g.1 m i) ∘ (pull β g m).symm) (L.comp (R g⁻¹))) :
    Equation (average β R P) (output β R T) K V D H L := by
  intro a
  simp only [apply_average,output,map_smul,map_sum,smul_eq_mul]
  simp_rw [mul_left_comm (D _) (Fintype.card Group3:ℝ)⁻¹,← mul_sum]
  conv_lhs => rhs; rhs; simp only [mul_sum]; rw [sum_comm]
  have he := sum_congr (s₁ := univ) rfl
    (fun g _ => conjugate β R P T K V D H L g hk (h g) a)
  rw [← he,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_add,
    inv_mul_cancel_left₀ (by positivity)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry
end
