module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope.Line

/-! Continuity of conditional mean shares and their transformation upon
interchanging the two planes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope

open MeasureTheory Set
open Split (Box Weight)

local notation "U" => Set.Icc (0 : ℝ) 1

variable {V : Type} [DecidableEq V] {d w : V → ℝ} {f : (V → ℝ) → ℝ}

theorem integral_flip (φ : ℝ → ℝ) : (∫ r in U, φ (1-r)) = ∫ r in U, φ r := by
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_comp_sub_left,
    sub_self, sub_zero]

theorem normal_flip (d : V → ℝ) (f : (V → ℝ) → ℝ) (w : V → ℝ) (i : V) :
    normal d (fun z => f (d-z)) (d-w) i = normal d f w i := by
  simp only [normal, line_flip, sub_sub_cancel]
  exact integral_flip (fun r => f (line d w i r))

theorem density_flip (d : V → ℝ) (f : (V → ℝ) → ℝ) (w : V → ℝ) (i : V) (r : ℝ) :
    density d (fun z => f (d-z)) (d-w) i r = density d f w i (1-r) := by
  rw [density, density, normal_flip, line_flip, sub_sub_cancel]

theorem mean_flip (hd : Box d) (hf : Weight d f) (hw : w ∈ Icc 0 d) (i : V) :
    mean d (fun z => f (d-z)) (d-w) i = 1 - mean d f w i := by
  rw [mean, ← integral_flip, mean]
  have hc := (density_cont d hf w i).continuousOn (s := U)
  simp only [density_flip, sub_sub_cancel, sub_mul, one_mul]
  rw [integral_unit_sub (g := fun r => r * density d f w i r) hc (continuousOn_id.mul hc), density_integral hd hf hw]

theorem look_coordinate (d : V → ℝ) (f : (V → ℝ) → ℝ) (w : V → ℝ) (i : V) :
    look d f w i (fun z => z i) = d i * mean d f w i := by
  simp only [look, line_same, mul_assoc, integral_const_mul, mean]

variable [Fintype V]

theorem mean_cont (d : V → ℝ) (hf : Continuous f) (hp : ∀ x, 0 < f x) (i : V) :
    Continuous (fun w => mean d f w i) := by
  have hl : Continuous (fun p : (V → ℝ) × ℝ => line d p.1 i p.2) :=
    continuous_fst.update i (continuous_snd.const_mul _)
  have hc : Continuous (fun w => normal d f w i) :=
    continuous_parametric_integral_of_continuous (μ := volume)
      (f := fun w r => f (line d w i r)) (hf.comp hl) isCompact_Icc
  have hm (w : V → ℝ) : 0 < normal d f w i := by
    have hs : ContinuousOn (fun r => f (line d w i r)) U := (hf.comp (line_cont _ _ _)).continuousOn
    obtain ⟨x,_,hk⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hs
    exact (hp _).trans_le ((integral_unit_const (f (line d w i x))).symm.trans_le
      (integral_unit_mono continuousOn_const hs (fun _ hr => hk hr)))
  exact continuous_parametric_integral_of_continuous (μ := volume)
    (f := fun w r => r * density d f w i r)
    (continuous_snd.mul ((hf.comp hl).div (hc.comp continuous_fst) (fun p => (hm p.1).ne')))
    isCompact_Icc

variable {E : Type} [Fintype E]

omit [DecidableEq V] in
theorem base_pos (u v : E → V) (J : E → ℝ) (d w : V → ℝ) :
    0 < Split.base u v J d w :=
  mul_pos (Moderate.Coupling.tableSum_pos _) (Moderate.Coupling.tableSum_pos _)

theorem base_mean_cont (u v : E → V) (J : E → ℝ) (d : V → ℝ) (i : V) :
    Continuous (fun w => mean d (Split.base u v J d) w i) :=
  mean_cont d (Split.base_weight _ _ _ _).cont (base_pos _ _ _ _) i

theorem plus_mean_cont {u v : E → V} {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e)
    (t : E → ℝ) (d : V → ℝ) (i : V) :
    Continuous (fun w => mean d (Split.plus u v J t d) w i) :=
  mean_cont d (Split.plus_weight _ _ hJ _ _).cont (fun w => mul_pos (base_pos _ _ _ _ _)
    (zero_lt_one.trans_le (Moderate.Exchange.one_le_tableRatio hJ _ w))) i

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope
end
