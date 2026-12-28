module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Definition

/-! # Measurability and deterministic bounds of the private height layer -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height

open MeasureTheory QFTInfra.Foundation StatisticalMechanics
open Root (embed nearest phase offsetLaw)

theorem window_nonneg (x : Point 2) : 0 ≤ window x := bump.nonneg

theorem window_le_one (x : Point 2) : window x ≤ 1 := bump.le_one

open scoped ContDiff in
theorem smooth_window : ContDiff ℝ ∞ window := by
  have h : ContDiff ℝ ∞ (fun x : Point 2 => ∑ i, (x i)^2) := by fun_prop
  exact bump.contDiff.comp h

theorem continuous_window : Continuous window := smooth_window.continuous

theorem measurable_select : Measurable (fun p : Site × Table => p.2 p.1) :=
  measurable_from_prod_countable_right fun i => measurable_pi_apply i

theorem measurable_value : Measurable (fun p : Table × Point 2 => value p.1 p.2) := by
  refine measurable_const.add (measurable_const.mul (Finset.measurable_fun_sum _ ?_))
  intro j _
  exact (measurable_subtypeVal.comp (measurable_select.comp
    (((Root.measurable_nearest.comp measurable_snd).add measurable_const).prodMk
      measurable_fst))).mul (continuous_window.measurable.comp
        ((Root.measurable_phase.comp measurable_snd).sub measurable_const))

theorem measurable_level (k : ℕ) (D : ℝ) (i : Site) :
    Measurable fun ω => level k D ω i :=
  measurable_value.comp (measurable_snd.prodMk (measurable_const.sub measurable_fst))

theorem value_mem (b : Table) (x : Point 2) : value b x ∈ Set.Icc (1 : ℝ) 2 := by
  let F (j : Site) := (b (nearest x + j)).val * window (phase x - embed j)
  have hp (j) : 0 ≤ F j := mul_nonneg (b _).property.1 (window_nonneg _)
  have hq (j) : F j ≤ 1 :=
    (mul_le_mul_of_nonneg_right (b _).property.2 (window_nonneg _)).trans
      ((one_mul _).le.trans (window_le_one _))
  have hs : ∑ j ∈ box 5, F j ≤ ((box 5).card : ℝ) := by
    simpa using Finset.sum_le_sum (s := box 5) (fun j _ => hq j)
  have hn : 0 ≤ amplitude := inv_nonneg.mpr (Nat.cast_nonneg _)
  have ht : amplitude * ∑ j ∈ box 5, F j ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hs hn).trans ?_
    exact inv_mul_le_one
  exact ⟨le_add_of_nonneg_right (mul_nonneg hn (Finset.sum_nonneg fun j _ => hp j)),
    (add_le_add_right ht (1 : ℝ)).trans_eq (by norm_num)⟩

theorem level_mem (k : ℕ) (D : ℝ) (ω : Label) (i : Site) : level k D ω i ∈ Set.Icc 1 2 :=
  value_mem _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height
end
