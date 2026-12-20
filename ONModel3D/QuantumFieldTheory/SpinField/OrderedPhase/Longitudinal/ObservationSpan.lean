module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.SparseLimit
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.CellPrediction
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.UnitLimit

/-! The orthogonal remainder argument of longitudinal-zero/proof.md,
lines 99–112. First pass to the limit in the cell size with t fixed. Only
the resulting deterministic inequality is sent to infinite strength. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Longitudinal.Sparse

open StatisticalMechanics.PhaseDiagram PolynomialField

variable {N : ℕ+} {β η c t : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {P Q V Z : Spin N → ℝ} {W : (Spin N → ℝ) →ₗ[ℝ] SpinSpace (width N)}

theorem inner_bound_of_comparison (hN : 4 ≤ N.val) (hβ : 0 < β) (he : IsErgodicGibbsState β ν)
    (hw : HasWave (encode N) ν W) (hP : DegreeLE 4 P) (hQ : DegreeLE 4 Q)
    (hA : DegreeLE 4 (weightedProduct P V c)) (hB : DegreeLE 4 (weightedProduct P Z c))
    (hV : Continuous V) (hZ : Continuous Z) (hv : ∀ s, |V s| ≤ 1) (hz : ∀ s, |Z s| ≤ 1)
    (hη : 0 < η) (h : ∀ s, P s ∈ Set.Icc η (1-η))
    (ha : (∫ σ, weightedProduct P V c (σ 0) ∂ν.toMeasure) = 0)
    (hb : (∫ σ, weightedProduct P Z c (σ 0) ∂ν.toMeasure) = 0)
    (ho : ⟪W Q,W P⟫_ℝ = 0) (hzero : W (weightedProduct P Z c) = 0) (ht : 0 < t)
    (hc : ∀ᶠ n in atTop, CellComparison ν P V Z t c n) :
    |⟪W (weightedProduct P V c),W Q⟫_ℝ * unitNewton| ≤
      2 * (1/t) * Real.sqrt (‖W Q‖^2 * unitNewton) := by
  have htA := (tendsto_full_square he hβ hw hA).sqrt
  have htB := (tendsto_full_square he hβ hw hB).sqrt
  have htQ := (tendsto_full_square he hβ hw hQ).sqrt
  have htP := (tendsto_cell_estimate_sq hN hβ he hw hQ hP ho hη h ht).sqrt
  have hl := (tendsto_full_pair he hβ hw hA hQ).abs
  have hr := (htA.mul htP).add ((htB.const_add (2 * (1/t))).mul htQ)
  simp only [hzero,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_mul,Real.sqrt_zero,
    mul_zero,zero_add,add_zero] at hr
  refine le_of_tendsto_of_tendsto hl hr ?_
  have hp : ∀ s, P s ∈ Set.Icc 0 1 := fun s =>
    Set.Icc_subset_Icc hη.le (sub_le_self _ hη.le) (h s)
  filter_upwards [hc,tendsto_dyadic_side.eventually (eventually_ge_atTop t)] with n hn hrn
  exact hn.abs_pair_le hP.isPolynomial.continuous hV hZ hQ.isPolynomial.continuous
    hp hv hz ha hb ht hrn

theorem inner_zero_of_comparison (hN : 4 ≤ N.val) (hβ : 0 < β) (he : IsErgodicGibbsState β ν)
    (hw : HasWave (encode N) ν W) (hP : DegreeLE 4 P) (hQ : DegreeLE 4 Q)
    (hA : DegreeLE 4 (weightedProduct P V c)) (hB : DegreeLE 4 (weightedProduct P Z c))
    (hV : Continuous V) (hZ : Continuous Z) (hv : ∀ s, |V s| ≤ 1) (hz : ∀ s, |Z s| ≤ 1)
    (hη : 0 < η) (h : ∀ s, P s ∈ Set.Icc η (1-η))
    (ha : (∫ σ, weightedProduct P V c (σ 0) ∂ν.toMeasure) = 0)
    (hb : (∫ σ, weightedProduct P Z c (σ 0) ∂ν.toMeasure) = 0)
    (ho : ⟪W Q,W P⟫_ℝ = 0) (hzero : W (weightedProduct P Z c) = 0)
    (hc : ∀ t : ℝ, 0 < t → ∀ᶠ n in atTop, CellComparison ν P V Z t c n) :
    ⟪W (weightedProduct P V c),W Q⟫_ℝ = 0 := by
  have ht := ((tendsto_id.const_div_atTop (1:ℝ)).const_mul 2).mul_const
    (Real.sqrt (‖W Q‖^2 * unitNewton))
  rw [mul_zero,zero_mul] at ht
  have hu : |⟪W (weightedProduct P V c),W Q⟫_ℝ * unitNewton| ≤ 0 := by
    apply ge_of_tendsto ht
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t hpos
    exact inner_bound_of_comparison hN hβ he hw hP hQ hA hB hV hZ hv hz hη h
      ha hb ho hzero hpos (hc t hpos)
  exact (mul_eq_zero.mp (abs_nonpos_iff.mp hu)).resolve_right unitNewton_pos.ne'

theorem wave_mem_of_comparison (hN : 4 ≤ N.val) (hβ : 0 < β) (he : IsErgodicGibbsState β ν)
    (hw : HasWave (encode N) ν W) (hP : DegreeLE 4 P)
    (hA : DegreeLE 4 (weightedProduct P V c)) (hB : DegreeLE 4 (weightedProduct P Z c))
    (hV : Continuous V) (hZ : Continuous Z) (hv : ∀ s, |V s| ≤ 1) (hz : ∀ s, |Z s| ≤ 1)
    (hη : 0 < η) (h : ∀ s, P s ∈ Set.Icc η (1-η))
    (ha : (∫ σ, weightedProduct P V c (σ 0) ∂ν.toMeasure) = 0)
    (hb : (∫ σ, weightedProduct P Z c (σ 0) ∂ν.toMeasure) = 0)
    (hzero : W (weightedProduct P Z c) = 0)
    (hc : ∀ t : ℝ, 0 < t → ∀ᶠ n in atTop, CellComparison ν P V Z t c n) :
    W (weightedProduct P V c) ∈ Submodule.span ℝ {W P} := by
  let A := weightedProduct P V c
  let α := ⟪W A,W P⟫_ℝ / ‖W P‖^2
  let Q := A - α • P
  have hQ : DegreeLE 4 Q := hA.sub (hP.smul α)
  have heq : W Q = W A - α • W P := by simp only [Q,map_sub,map_smul]
  have ho : ⟪W Q,W P⟫_ℝ = 0 := by
    rw [heq,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    by_cases hz' : W P = 0
    · simp [hz']
    · exact sub_eq_zero.mpr (div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hz'))).symm
  have hzero' := inner_zero_of_comparison hN hβ he hw hP hQ hA hB hV hZ hv hz hη h ha hb
    ho hzero hc
  have hnorm : ⟪W Q,W Q⟫_ℝ = 0 := by
    calc
      _ = ⟪W A - α • W P,W Q⟫_ℝ := congrArg (fun v => ⟪v,W Q⟫_ℝ) heq
      _ = 0 := by
        rw [inner_sub_left,real_inner_smul_left,real_inner_comm (W Q) (W P),ho]
        simpa only [mul_zero,sub_zero] using hzero'
  have hzQ := (inner_self_eq_zero (𝕜 := ℝ)).mp hnorm
  rw [heq] at hzQ
  exact Submodule.mem_span_singleton.mpr ⟨α,(sub_eq_zero.mp hzQ).symm⟩

end Longitudinal.Sparse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
