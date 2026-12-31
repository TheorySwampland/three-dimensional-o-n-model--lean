module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Multi.Adjoin
import Mathlib.Tactic.Positivity

/-! The fast one-input bound on a support of size at least
two is the only linear estimate needed beyond the column
and the one-cell residual. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration

open Filter
open scoped Topology


open ContinuousLinearMap (fst snd inl)
variable {E U V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {C b D γ : ℝ} {M : ℕ}

namespace Data

variable {d : Data E U} {T : ℕ → V →L[ℝ] E × V}

theorem Bounds.adjoin (hd : d.Bounds C b D γ) (hC : 1 ≤ C) (hb : 0 < b)
    (ht : ∀ j, ‖T j‖ ≤ b^(3-γ)) :
    (d.adjoin T).Bounds (C+1) b D γ := by
  have h := zero_le_one.trans hC
  have hh : C ≤ C+1 := le_add_of_nonneg_right zero_le_one
  have hi (x : E) : ‖(x,(0:V))‖ = ‖x‖ := by
    rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
  have hz : 0 ≤ C+1 := h.trans hh
  constructor
  · intro j
    refine ContinuousLinearMap.opNorm_le_bound _ hz fun x => ?_
    change ‖d.Q j x.1‖ ≤ _
    exact ((d.Q j).le_of_opNorm_le ((hd.read j).trans hh) x.1).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le x) hz)
  · intro j
    refine ContinuousLinearMap.opNorm_le_bound _ hz fun y => ?_
    change ‖(d.S j y,(0:V))‖ ≤ _
    rw [hi]
    exact (d.S j).le_of_opNorm_le ((hd.insert j).trans hh) y
  · intro j
    refine ContinuousLinearMap.opNorm_le_bound _ hz fun y => ?_
    rw [adjoin_lift,hi]
    exact (d.lift j).le_of_opNorm_le ((hd.lift j).trans hh) y
  · intro j
    exact (hd.back j).trans (mul_le_mul_of_nonneg_right hh (by unfold boost; positivity))
  intro j x hx
  rw [adjoin_apply]
  refine (norm_add_le _ _).trans ?_
  rw [hi,add_mul,one_mul,add_mul]
  exact add_le_add ((hd.high j x.1 hx).trans
    (mul_le_mul_of_nonneg_left (norm_fst_le x) (by positivity)))
    (((T j).le_of_opNorm_le (ht j) x.2).trans
      (mul_le_mul_of_nonneg_left (norm_snd_le x) (by positivity)))

end Data

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration
end
