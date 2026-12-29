module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Cell.Local

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Regular

/-! Continuous approximation within the same finite set of
observed spins, preserving the uniform bound on the reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank.Mirror

open Filter MeasureTheory StatisticalMechanics
open Recovery.Cell (information information_le)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

theorem local_approximation (ν : ProbabilityMeasure Ω) {T : Finset Site} {X : Ω → ℝ}
    (hX : Measurable[information (T : Set Site)] X) (hb : ∀ σ, |X σ| ≤ 1) :
    ∃ A : ℕ → Ω → ℝ, (∀ n, Continuous (A n)) ∧
      (∀ n, DependsOn (A n) (T : Set Site)) ∧ (∀ n σ, |A n σ| ≤ 1) ∧
      Tendsto (fun n => ∫ σ, |A n σ-X σ| ∂ν.toMeasure) atTop (𝓝 0) := by
  let R := (T : Set Site).domRestrict (π := fun _ => Spin 2)
  obtain ⟨g,hg,he⟩ := Measurable.exists_eq_measurable_comp (f := R) hX
  let ρ := ν.toMeasure.map R
  have hRc : Continuous R := continuous_pi fun i => continuous_apply i.val
  have hRm : Measurable R := Set.measurable_restrict _
  let : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff hRm.aemeasurable).mpr inferInstance
  have hi : MemLp g 1 ρ := by
    rw [memLp_map_measure_iff hg.aestronglyMeasurable hRm.aemeasurable,← he]
    exact MemLp.of_bound (hX.mono (information_le _) le_rfl).aestronglyMeasurable 1
      (.of_forall fun ω => by simpa only [Real.norm_eq_abs] using hb ω)
  have hd := ContinuousMap.toLp_denseRange ℝ ρ ℝ (p := 1) (by norm_num)
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp (hd (hi.toLp g))
  choose F hF using hu
  have hf : TendstoInMeasure ρ (fun n => ⇑(F n)) atTop g := by
    refine (tendstoInMeasure_of_tendsto_Lp ht).congr (fun n => ?_) hi.coeFn_toLp
    rw [← hF n]
    exact ContinuousMap.coeFn_toLp _ _
  obtain ⟨k,_,hk⟩ := hf.exists_seq_tendsto_ae
  let A (n : ℕ) (ω : Ω) := max (-1) (min (F (k n) (R ω)) 1)
  have ha (n : ℕ) : Continuous (A n) :=
    continuous_const.max (((F (k n)).continuous.comp hRc).min continuous_const)
  have hA (n : ℕ) (ω : Ω) : |A n ω| ≤ 1 :=
    abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  refine ⟨A,ha,fun n ω ω' hw => congrArg (fun u => max (-1) (min (F (k n) u) 1))
    (funext fun j => hw j.val j.prop),hA,?_⟩
  rw [← integral_zero (μ := ν.toMeasure) (G := ℝ)]
  refine tendsto_integral_of_dominated_convergence (fun _ => (2:ℝ))
    (fun n => (continuous_abs.measurable.comp ((ha n).measurable.sub (hX.mono (information_le _) le_rfl))).aestronglyMeasurable)
    (integrable_const _) (fun n => .of_forall fun ω => ?_) ?_
  · rw [Real.norm_eq_abs,abs_abs]
    exact (abs_sub _ _).trans ((add_le_add (hA n ω) (hb ω)).trans_eq (by norm_num))
  · filter_upwards [ae_of_ae_map hRm.aemeasurable hk] with ω hω
    have hw : Tendsto (fun n => F (k n) (R ω)) atTop (𝓝 (X ω)) := by
      rw [he]
      exact hω
    have ht' := (tendsto_const_nhds (x := (-1:ℝ))).max (hw.min (tendsto_const_nhds (x := (1:ℝ))))
    rw [min_eq_left (abs_le.mp (hb ω)).2,max_eq_right (abs_le.mp (hb ω)).1] at ht'
    simpa only [A,sub_self,abs_zero] using (ht'.sub_const (X ω)).abs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank.Mirror
end
