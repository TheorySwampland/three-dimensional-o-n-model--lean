module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.SparseLimit
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.UnitLimit

/-! The radial rank bound of continuity/small.md, lines 29–39. First the
resolution tends to infinity at fixed t, then the estimation error tends to
zero. The projection formula also works when the radial wave vanishes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

namespace Radial

open Longitudinal Longitudinal.Sparse PolynomialField

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {W : (Spin N → ℝ) →ₗ[ℝ] SpinSpace (width N)} {r : Spin N → ℝ}

theorem degree_binary (hd : DegreeLE 2 r) : DegreeLE 4 (binary r) :=
  ((((DegreeLE.const 1).add hd).smul (1/3 : ℝ)).mono (by decide)).congr fun s => by
    unfold binary
    ring

theorem degree_residual (hd : DegreeLE 2 r) (a : ℝ) :
    DegreeLE 4 (residual a ∘ r) :=
  (hd.pow 2).sub ((hd.mono (by decide)).smul a)

theorem Associated.residual_bound (ha : Associated ν.toMeasure r)
    (hN : 2 ≤ N.val) (hβ : 0 < β) (he : IsErgodicGibbsState β ν) (hw : HasWave (encode N) ν W)
    (hd : DegreeLE 2 r) (hr : ∀ s, r s ∈ Set.Icc 0 1)
    {a t : ℝ} (ho : ⟪W (residual a ∘ r), W r⟫_ℝ = 0) (ht : 0 < t) :
    ‖W (residual a ∘ r)‖^2 * unitNewton ≤ (slopeBound a)^2 * (9/t^2) := by
  have hb : binary r = (1/3 : ℝ) • ((fun _ => (1 : ℝ)) + r) := by
    funext s
    simp only [binary, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    ring
  have hperp : ⟪W (residual a ∘ r), W (binary r)⟫_ℝ = 0 := by
    rw [hb, map_smul, map_add, hw.const, zero_add, real_inner_smul_right, ho, mul_zero]
  have hQ := degree_residual hd a
  have hlim := (tendsto_full_square he hβ hw hQ).sub
    (tendsto_cell_estimate_sq_of_two_le hN hβ he hw hQ (degree_binary hd) hperp
      (by norm_num : (0 : ℝ) < 1/3) (binary_bounds hr) ht)
  rw [sub_zero] at hlim
  apply le_of_tendsto hlim
  filter_upwards [tendsto_dyadic_side.eventually (eventually_gt_atTop t)] with n hR
  have hu := ha.binary_prediction hd.isPolynomial.continuous hr ht hR a
  dsimp only at hu
  rw [predictionError_estimate ν.toMeasure
    (continuous_cellWeight (continuous_binary hd.isPolynomial.continuous) t n)
    (cellWeight_nonneg ht hR.le (binary_mem hr)) (sum_cellWeight (binary r) t n)
    (continuous_fullSample ν hQ.isPolynomial.continuous n)] at hu
  exact hu

theorem Associated.square_span (ha : Associated ν.toMeasure r)
    (hN : 2 ≤ N.val) (hβ : 0 < β) (he : IsErgodicGibbsState β ν) (hw : HasWave (encode N) ν W)
    (hd : DegreeLE 2 r) (hr : ∀ s, r s ∈ Set.Icc 0 1) :
    W (r^2) ∈ Submodule.span ℝ {W r} := by
  let a := ⟪W (r^2),W r⟫_ℝ / ‖W r‖^2
  have heq : W (residual a ∘ r) = W (r^2) - a • W r := by
    change W (r^2 - a • r) = _
    rw [map_sub, map_smul]
  have ho : ⟪W (residual a ∘ r),W r⟫_ℝ = 0 := by
    rw [heq,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    by_cases hz : W r = 0
    · simp [hz]
    · exact sub_eq_zero.mpr (div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))).symm
  have hlim : Tendsto (fun t : ℝ => (slopeBound a)^2 * (9/t^2)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ((tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)) :
        Tendsto (fun t : ℝ => 9/t^2) atTop (𝓝 0)).const_mul ((slopeBound a)^2))
  have hz : ‖W (residual a ∘ r)‖^2 * unitNewton ≤ 0 := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact ha.residual_bound hN hβ he hw hd hr ho ht
  have hn := le_of_mul_le_mul_right (hz.trans_eq (zero_mul _).symm) unitNewton_pos
  have hw0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hn (sq_nonneg _)))
  rw [heq] at hw0
  exact Submodule.mem_span_singleton.mpr ⟨a,(sub_eq_zero.mp hw0).symm⟩

end Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
