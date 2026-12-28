module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Build
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Support

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Result

/-! # Local control of each scalar before cubic projection -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

variable {ν μ : Law} {r k : ℕ} {X : Observable} {B ℓ M : ℝ}

theorem Controlled.lp2 (h : Controlled ν r B X) (hμ : Input ν r μ) :
    MemLp X 2 μ.toMeasure ∧ lpNorm X 2 μ.toMeasure ≤ B := by
  have hm := h.bounded.1.aestronglyMeasurable (μ := μ.toMeasure)
  refine ⟨(memLp_two_iff_integrable_sq hm).mpr ((bounded_sq h.bounded).integrable μ), ?_⟩
  have he := Real.sqrt_le_iff.mpr ⟨h.nonneg, h.moment μ hμ⟩
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hm]
  rw [Real.sqrt_eq_rpow] at he
  simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, sq_abs, one_div] using! he

theorem Controlled.inBox (h : Controlled ν r B X) : Displacement.InBox ν r X :=
  ⟨h.bounded.1, (h.lp2 (Or.inl rfl)).1, h.support⟩

theorem Net.scalars_controlled (W : Window) (H : Marks) (hν : IsFreeBoundaryState betaChi ν)
    (hk : 4 ≤ (k : ℝ)) (hℓ : 4 ≤ ℓ) (hM : 1 ≤ M) (c : Part) :
    Controlled ν (Net.reach ℓ M) (Net.bound W k * ℓ⁻¹ ^ 3 * M ^ 24)
      ((Net.plan W ν H k ℓ M).scalars ν ℓ M ((k : ℝ)^3) c) := by
  have h := Net.valid_plan W H hν hk hℓ hM
  have ha := Signal.rate_pos (Net.variancePrice W k)
  have hB : 1 ≤ max (2 : ℝ) (Net.variancePrice W k) :=
    (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _)
  have hK : 0 < (k : ℝ)^3 := by positivity
  have ht : 0 < ℓ := by positivity
  have hP := Net.bound_pos W hk
  refine (h.controlled ha hB hM hK.le ht c).mono
    ((simplify_cost h ha hB hK ht hM).trans ?_)
  exact div_le_self (by positivity : 0 ≤ Net.bound W k * ℓ⁻¹ ^ 3 * M ^ 24) (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid
end
