module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Mask.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Walk.Measure

/-! Averaging fixed spins commutes with the path integral on words avoiding the observed set. The reference walk has finite mass before multiplication by the final partition function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction

open MeasureTheory Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Capacity
open scoped Topology ComplexConjugate InnerProductSpace ENNReal
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
variable (g : Bridge.Graph I E) (S : Finset I) (a b : I)

def avoiding : Measure (History I) :=
  Measure.sum fun w : List I => if finish a w = b ∧ ∀ i ∈ a :: w, i ∉ S
    then Walk.history g b a w (initial 1) else 0

theorem avoiding_le : avoiding g S a b ≤ Walk.paths g a b (initial 1) := by
  intro s
  rw [avoiding,Walk.paths,Measure.sum_apply_of_countable,Measure.sum_apply_of_countable]
  refine tsum_le_tsum fun w => ?_
  split
  · rename_i h
    rw [ite_eq_left h.1]
  · exact zero_le

theorem avoiding_finite : IsFiniteMeasure (avoiding g S a b) := by
  let μ := Walk.paths g a b (initial 1)
  have ht : ENNReal.ofReal (vacuum g 0) * μ Set.univ ≤ ENNReal.ofReal (source g (initial 1 0) a b) := by
    rw [← lintegral_const,← Walk.stop_source g (h := initial 1) zero_le_one a b,
      ← Walk.paths_stop g _ _ _ (continuous_vacuum g)]
    apply lintegral_mono_ae
    filter_upwards [Walk.paths_bound g a b (h := initial 1) zero_le_one] with u hu
    exact ENNReal.ofReal_le_ofReal (vacuum_mono g hu.1)
  refine ⟨lt_of_le_of_lt (avoiding_le g S a b Set.univ) (show μ Set.univ < ⊤ from ?_)⟩
  apply lt_top_iff_ne_top.mpr
  intro h
  rw [h,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (vacuum_pos g _)).ne'] at ht
  exact (not_le_of_gt ENNReal.ofReal_lt_top) ht

theorem avoiding_eval {f : (I → ℝ) → ℝ} (hf : Continuous f) :
    (∫⁻ u, ENNReal.ofReal (f (u 0)) ∂avoiding g S a b) =
      restrictedMass g S f a b := by
  rw [avoiding,lintegral_sum_measure,restrictedMass]
  refine tsum_congr fun w => ?_
  split
  · exact Walk.history_eval g b a w (initial 1) (f := fun u => ENNReal.ofReal (f (u 0)))
      ((hf.measurable.comp (measurable_pi_apply 0)).ennreal_ofReal)
  · exact lintegral_zero_measure _

theorem average_splice {F : (I → Spin 2) → ℝ} (hf : Continuous F) :
    (∫ ξ, ∫ η, F (splice S η ξ) ∂LeeYang.prior I 2 ∂LeeYang.prior I 2) =
      ∫ σ, F σ ∂LeeYang.prior I 2 := by
  have hp : MeasurePreserving (fun p : (I → Spin 2) × (I → Spin 2) => splice S p.2 p.1)
      ((LeeYang.prior I 2).prod (LeeYang.prior I 2)) (LeeYang.prior I 2) :=
    measurePreserving_snd.comp (splice_preserving S)
  refine Eq.trans ?_ ((integral_map hp.aemeasurable hf.aestronglyMeasurable).symm.trans
    (congrArg (fun μ => ∫ σ, F σ ∂μ) hp.map_eq))
  exact (integral_prod _ ((hf.comp ((continuous_splice S).comp continuous_swap)).integrable_of_hasCompactSupport
    (.of_compactSpace _))).symm

omit [Fintype I] [DecidableEq I] in
theorem density_eq (q : I → ℝ) (σ : I → Spin 2) :
    density g q σ = XY.angleWeight g.charge (g.weaken q) 1 (XY.points I σ) := by
  simp only [density,XY.angleWeight,XY.inner_eq,Pi.one_apply,mul_one]
  rfl

omit [DecidableEq I] in
theorem integral_density (q : I → ℝ) :
    (∫ σ, density g q σ ∂LeeYang.prior I 2) = vacuum g q := by
  simp only [density_eq,vacuum,XY.partition]
  exact (XY.points_preserving I).integral_comp (XY.points I).measurableEmbedding _

theorem average_fixed (q : I → ℝ) :
    (∫⁻ ξ, ENNReal.ofReal (fixedVacuum g S ξ q) ∂LeeYang.prior I 2) =
      ENNReal.ofReal (vacuum g q) := by
  have hc : Continuous (fun ξ => fixedVacuum g S ξ q) :=
    (fixed_cont g S).comp (continuous_id.prodMk continuous_const)
  rw [← ofReal_integral_eq_lintegral_ofReal (hc.integrable_of_hasCompactSupport
    (.of_compactSpace _)) (Eventually.of_forall fun ξ => (fixed_pos g S ξ q).le)]
  exact congrArg ENNReal.ofReal ((average_splice S (F := density g q)
    ((density_cont g).comp (continuous_const.prodMk continuous_id))).trans (integral_density g q))

theorem average_walk :
    (∫⁻ ξ, restrictedMass g S (fixedVacuum g S ξ) a b ∂LeeYang.prior I 2) =
      restrictedMass g S (vacuum g) a b := by
  let := avoiding_finite g S a b
  have hc (ξ : I → Spin 2) : Continuous (fixedVacuum g S ξ) :=
    (fixed_cont g S).comp (continuous_const.prodMk continuous_id)
  rw [← avoiding_eval g S a b (continuous_vacuum g)]
  refine Eq.trans (lintegral_congr (fun ξ =>
    (avoiding_eval g S a b (hc ξ)).symm)) ?_
  have hm : Measurable (fun p : (I → Spin 2) × History I =>
      ENNReal.ofReal (fixedVacuum g S p.1 (p.2 0))) :=
    ((fixed_cont g S).measurable.comp
      (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))).ennreal_ofReal
  refine Eq.trans (lintegral_lintegral_swap (μ := LeeYang.prior I 2)
    (ν := avoiding g S a b) (f := fun ξ u => ENNReal.ofReal (fixedVacuum g S ξ (u 0)))
    hm.aemeasurable) ?_
  exact lintegral_congr (fun u => average_fixed g S (u 0))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction
end
