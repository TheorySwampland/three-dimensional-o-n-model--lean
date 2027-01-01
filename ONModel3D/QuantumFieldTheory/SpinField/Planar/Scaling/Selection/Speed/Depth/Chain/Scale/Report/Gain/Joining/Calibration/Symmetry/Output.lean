module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Invariant

/-! Undo the letter and graph transformations on the output.
Averaging the resulting family costs nothing in the sum of norms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry

open Finset
open Recovery.Letter.Restart.Symmetry (Group3 digit)
open Precision.Activity (size residue)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A E : Type} [Fintype A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (β : Group3 →* Equiv.Perm A) (R : Group3 → E →L[ℝ] E)
    (P : Children A E m → A → E) (V : Children A E m)
local notation "c" => (Fintype.card Group3:ℝ)⁻¹

def output (V : Children A E m) (a : A) :=
  c • ∑ g, R g⁻¹ (P (move β R g V) ((β g).symm a))

theorem output_zero (hp : ∀ V, ∑ a, P V a = 0) : ∑ a, output β R P V a = 0 := by
  simp only [output,← smul_sum]
  rw [sum_comm]
  refine Eq.trans (congrArg (c • ·) (sum_eq_zero fun g _ => ?_)) (smul_zero _)
  rw [← map_sum,Equiv.sum_comp (β g).symm,hp,map_zero]

def rotate (g : Group3) (p : Law A) : Law A where
  mass a := p.mass (β g a)
  positive _ := p.positive _
  total := (Equiv.sum_comp (β g) p.mass).trans p.total

theorem rotate_based (p : Law A) (g : Group3) :
    move β R g (based p V) = based (rotate β g p) (move β R g V) := by
  funext i a
  simp only [move,based,residue,letter_apply,map_sub,map_smul,← map_sum,Equiv.sum_comp (β g),rotate]

theorem output_bound {C y : ℝ} (hR : ∀ g, ‖R g‖ ≤ 1)
    (hP : ∀ (p : Law A) (V : Children A E m), (∀ i, size (V i) ≤ y) →
      size (P (based p V)) ≤ C)
    (hv : ∀ i, size (V i) ≤ y) (p : Law A) : size (output β R P (based p V)) ≤ C := by
  let f (g : Group3) := P (move β R g (based p V))
  have hf (g : Group3) : size (f g) ≤ C := by
    unfold f
    rw [rotate_based]
    exact hP _ _ fun i => (letter_size β R hR g _).trans (hv _)
  have hg (a : A) : ‖output β R P (based p V) a‖ ≤ c * ∑ g, ‖f g ((β g).symm a)‖ := by
    rw [output,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ c)]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun g _ => ?_))
      (by positivity)
    exact ((R g⁻¹).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hR _))
  refine (sum_le_sum (s := univ) fun a _ => hg a).trans ?_
  rw [← mul_sum,sum_comm]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) (g := fun _ => C) (fun g _ => ?_))
    (by positivity : 0 ≤ c)).trans_eq ?_
  · exact (Equiv.sum_comp (β g).symm (fun a => ‖f g a‖)).le.trans (hf _)
  rw [sum_const,card_univ,nsmul_eq_mul,inv_mul_cancel_left₀ (by positivity)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry
end
