module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Compare.Source
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Window.Assembly
public import ONModel3D.StatisticalMechanics.ExternalField.Mixed.Square

/-! The logarithmic derivative of a normalized Laplace reading is the
tilted mean of its source. A uniform comparison of the coordinate means
therefore compares the two readings themselves. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Compare

open Filter ExternalField
open LeeYang (mean bias)

variable {N : ℕ+} {β h : ℝ} {a j : Fin N} {S Λ : Finset Site} {b w : Profile N}
open LeeYang (log_partition_deriv)
open FixedCenter.Large.Window (mean_exp_eq)
open LayerBridge.Capacity (mean_le mean_mono mean_const)

variable {H G : Pattern N Λ → ℝ} {δ : ℝ}

theorem increment (hs : ∀ x ∉ S, b x = 0) (hH : Continuous H) (hG : Continuous G)
    (hd : 0 ≤ δ)
    (hy : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x : ↥Λ, x.val ∈ S → ∀ i,
      |mean (fun σ => H σ + t * source Λ b 0 σ) (bias x i) -
        mean (fun σ => G σ + t * source Λ b 0 σ) (bias x i)| ≤ δ) :
    |mean H (fun σ => Real.exp (source Λ b 0 σ)) -
      mean G (fun σ => Real.exp (source Λ b 0 σ))| ≤ Real.exp (weight S b) * (weight S b * δ) := by
  let F := source Λ b 0
  have hf : Continuous F := Mixed.continuous_source _ _ _
  have bound (V : Pattern N Λ → ℝ) (hv : Continuous V) :
      mean V (fun σ => Real.exp (F σ)) ≤ Real.exp (weight S b) :=
    mean_le hv hf.rexp fun σ => Real.exp_le_exp.mpr (le_of_abs_le (source_bound hs σ))
  let U (t : ℝ) := Real.log (LeeYang.partition fun σ => H σ + t * F σ) -
    Real.log (LeeYang.partition fun σ => G σ + t * F σ)
  have hu : |U 1 - U 0| ≤ weight S b * δ :=
    PhaseDiagram.abs_sub_le_of_hasDerivAt_unit
      (g := fun t => mean (fun σ => H σ + t * F σ) F - mean (fun σ => G σ + t * F σ) F)
      (fun t => (log_partition_deriv hH hf t).sub (log_partition_deriv hG hf t))
      (fun t ht => mean_change hs (hH.add (continuous_const.mul hf))
        (hG.add (continuous_const.mul hf)) hd (hy t ht))
  have hpH := LeeYang.partition_pos hH
  have hpG := LeeYang.partition_pos hG
  have hfH := LeeYang.partition_pos (hH.fun_add hf)
  have hfG := LeeYang.partition_pos (hG.fun_add hf)
  refine PhaseDiagram.abs_sub_le_of_log_bound ?_ ?_ (bound H hH) (bound G hG) ?_
  · rw [mean_exp_eq]
    exact div_pos hfH hpH
  · rw [mean_exp_eq]
    exact div_pos hfG hpG
  · rw [mean_exp_eq,mean_exp_eq,Real.log_div hfH.ne' hpH.ne',Real.log_div hfG.ne' hpG.ne']
    simp only [U,one_mul,zero_mul,add_zero] at hu
    exact le_trans (le_of_eq (congrArg abs (by unfold F; ring))) hu

theorem lower (hH : Continuous H) (hs : ∀ x ∉ S, b x = 0) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Real.exp (-weight S b) ≤ mean H (fun σ => Real.exp (t * source Λ b 0 σ)) := by
  refine (mean_const hH _).symm.trans_le
    (mean_mono hH continuous_const (continuous_const.mul (Mixed.continuous_source _ _ _)).rexp
      fun σ => Real.exp_le_exp.mpr ?_)
  apply (abs_le.mp (show |t * source Λ b 0 σ| ≤ weight S b from ?_)).1
  rw [abs_mul,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (source_bound hs σ)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Compare
end
