module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Edit

/-! If the limiting child variation is fixed by simultaneous
site, letter and graph transformations, the averaged edit is exactly
equivariant on the original word alphabet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry

open Finset
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3 digit)
open Precision.Activity (residue)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A E : Type} [Fintype A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m r : ℕ} (β : Group3 →* Equiv.Perm A) (R : Group3 → E →L[ℝ] E)
    (P : Adjustment A E m r) (p : Law A) (V : Children A E m)

def based (p : Law A) (V : Children A E m) : Children A E m := fun i => residue p (V i)

def apply (P : Adjustment A E m r) (V : Children A E m) (w : Word A m) (a : A) :=
  ∑ i, P.read i w a (V i)

theorem move_based (hp : ∀ g a, p.mass (β g a) = p.mass a) (g : Group3) :
    move β R g (based p V) = based p (move β R g V) := by
  funext i a
  simp only [move,based,residue,letter_apply,map_sub,map_smul,← map_sum,Equiv.sum_comp (β g),hp]

theorem apply_turn (g : Group3) (w : Word A m) (a : A) :
    apply (turn β R P g) V w a =
      apply P (move β R g V) (pull β g m w) ((β g).symm a) := by
  unfold apply
  refine (Fintype.sum_equiv (digit g.1 m) _ _ fun i => ?_).symm
  simp only [turn,Equiv.symm_apply_apply]
  rfl

theorem apply_average (w : Word A m) (a : A) :
    apply (average β R P) V w a =
      (Fintype.card Group3:ℝ)⁻¹ * ∑ g, apply P (move β R g V) (pull β g m w) ((β g).symm a) := by
  simp_rw [← apply_turn]
  simp only [apply,average,Pi.smul_apply,Finset.sum_apply,_root_.smul_apply,
    _root_.sum_apply,smul_eq_mul,← mul_sum]
  rw [sum_comm]

theorem change_eq : P.change p V = apply P (based p V) := rfl

theorem equivariant (h : Fixed β R (based p V)) :
    Equivariant β ((average β R P).change p V) := by
  have he : (average β R P).change p V = symmetrize β (P.change p V) := by
    rw [change_eq,change_eq]
    funext w a
    rw [apply_average,symmetrize]
    exact congrArg (_ * ·) (sum_congr rfl fun g _ => by rw [h g])
  rw [he]
  exact symmetric β _

theorem invariant (hp : ∀ g a, p.mass (β g a) = p.mass a) (h : Fixed β R V) :
    Equivariant β ((average β R P).change p V) :=
  equivariant β R P p V fun g => by rw [move_based β R p V hp,h g]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry
end
