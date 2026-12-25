module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold.Definition

/-! Continuous observables in the center and difference angles of a folded graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold

open StatisticalMechanics.PhaseDiagram XY NonGaussian.Bridge

variable {I E : Type}

theorem continuous_first (r : I → ℝ) : Continuous (first r) :=
  continuous_pi fun i =>
    continuous_const.mul (continuous_re.comp ((continuous_apply i).comp continuous_snd))

theorem continuous_second (r : I → ℝ) : Continuous (second r) :=
  continuous_pi fun i =>
    continuous_const.mul (continuous_im.comp ((continuous_apply i).comp continuous_snd))

theorem continuous_word (l : List I) : Continuous (fun x : I → ℝ => word x l) := by
  induction l with
  | nil => exact continuous_const
  | cons i l ih => exact (continuous_apply i).mul ih

private theorem continuous_ratio (i j : I) :
    Continuous (fun z : Sample I => re (z.1 i / z.1 j)) :=
  continuous_re.comp (((continuous_apply i).comp continuous_fst).div'
    ((continuous_apply j).comp continuous_fst))

theorem continuous_signal (r : I → ℝ) :
    Continuous (fun z : Sample I => signal z.1 (second r z)) :=
  continuous_pi fun i => continuous_pi fun j =>
    ((continuous_const.mul (continuous_ratio i j)).mul
      ((continuous_apply i).comp (continuous_second r))).mul
      ((continuous_apply j).comp (continuous_second r))

variable [Fintype E] (g : Graph I E)

theorem continuous_energy (r : I → ℝ) :
    Continuous (fun z : Sample I => energy g z.1 (first r z) (second r z)) := by
  have hf (i) := (continuous_apply i).comp (continuous_first r)
  have hs (i) := (continuous_apply i).comp (continuous_second r)
  exact continuous_finsetSum _ fun e _ =>
    (continuous_const.mul (continuous_ratio (g.left e) (g.right e))).mul
      (((hf _).mul (hf _)).add ((hs _).mul (hs _)))

theorem continuous_cost (c : ℝ) (P : Pay I) (r : I → ℝ) :
    Continuous (fun z : Sample I => cost g c P z.1 (first r z) (second r z)) :=
  (continuous_const.add (P.continuous.comp (continuous_signal r))).mul (continuous_energy g r).rexp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold
end
