module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Word

/-! Evaluate the correction on a transformed letter vector at each
child. The graph action used here need only be contractive. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry

open Finset
open Recovery.Letter.Restart.Symmetry (Group3 digit)
open Precision.Activity (size)
open scoped Classical

variable {A E : Type} [Fintype A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (β : Group3 →* Equiv.Perm A) (R : Group3 → E →L[ℝ] E)

def letter (g : Group3) : (A → E) →L[ℝ] A → E :=
  ContinuousLinearMap.pi fun a => (R g).comp (ContinuousLinearMap.proj (β g a))

omit [Fintype A] in
theorem letter_apply (g : Group3) (v : A → E) (a : A) :
    letter β R g v a = R g (v (β g a)) := rfl

theorem letter_total (g : Group3) (v : A → E) :
    ∑ a, letter β R g v a = R g (∑ a, v a) := by
  simp only [letter_apply,← map_sum,Equiv.sum_comp (β g)]

theorem letter_bound (h : ∀ g, ‖R g‖ ≤ 1) (g : Group3) : ‖letter β R g‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun a =>
    ((R g).le_opNorm_of_le (norm_le_pi_norm v (β g a))).trans
      (mul_le_of_le_one_left (norm_nonneg _) (h g))

theorem letter_size (h : ∀ g, ‖R g‖ ≤ 1) (g : Group3) (v : A → E) :
    size (letter β R g v) ≤ size v := by
  unfold size
  refine le_trans ?_ (Equiv.sum_comp (β g) (fun a => ‖v a‖)).le
  exact sum_le_sum fun a _ => ((R g).le_opNorm (v (β g a))).trans
    (mul_le_of_le_one_left (norm_nonneg _) (h g))

def move (g : Group3) (V : Children A E m) : Children A E m :=
  fun i => letter β R g (V (digit g.1 m i))

def Fixed (V : Children A E m) := ∀ g, move β R g V = V

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry
end
