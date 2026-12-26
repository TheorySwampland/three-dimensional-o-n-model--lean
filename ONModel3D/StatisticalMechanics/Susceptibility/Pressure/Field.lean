module

public import ONModel3D.StatisticalMechanics.Susceptibility.Pressure.Angle
public import ONModel3D.StatisticalMechanics.Susceptibility.Cycle.Cube

/-! Pay at most one field strength per site to return to the zero-field expectation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Pressure

open MeasureTheory Filter PhaseDiagram
open FixedCenter.Large (prismMap twist uniform action)
open FixedCenter.Large.Charge (plane layerKernel level cycle sectionLevel)
open Stiffness.Slab (Plate fieldPotential)
open scoped Topology InnerProductSpace

variable {N : ℕ+} {i j : Fin N} {β h t : ℝ} {M n : ℕ}

open FixedCenter.Large
open Stiffness.Slab (act act_eq_energy)
open LeeYang (prior projection)
variable {k r : ℕ}

theorem cost_le (hh : 0 ≤ h) (i : Fin N) (β : ℝ) (σ : DyadicTorus k → Spin N) :
    Real.exp (-(h*Fintype.card (DyadicTorus k))) *
      torusWeight β (dyadicProjection k) σ ≤ Real.exp (energy β i h k σ) := by
  change Real.exp _ * Real.exp (action β (dyadicProjection k) σ) ≤ _
  rw [← Real.exp_add,energy_eq,Real.exp_le_exp,add_comm]
  refine add_le_add le_rfl ?_
  have hs : -(Fintype.card (DyadicTorus k) : ℝ) ≤ ∑ x, (σ x).val i := by
    simpa using Finset.sum_le_sum (s := Finset.univ)
      (fun x _ => (abs_le.mp (ExternalField.Decay.abs_coord_le x i σ)).1)
  simpa using mul_le_mul_of_nonneg_left hs hh

theorem ratio_pos (hβ : 0 ≤ β) (hh : 0 ≤ h) (i j : Fin N) (t : ℝ) (k : ℕ)
    (σ : DyadicTorus k → Spin N) : 0 < ratio β i j h t k σ :=
  zero_lt_one.trans_le (Plane.one_le_localRatio (fun _ => hβ) (fun _ => hh) _ _)

theorem ratio_integrable (β : ℝ) (i j : Fin N) (h t : ℝ) (k : ℕ) :
    Integrable (fun σ => ratio β i j h t k σ * Real.exp (energy β i h k σ))
      (prior (DyadicTorus k) N) :=
  ((Plane.continuous_localRatio _).mul
    (Stiffness.Slab.continuous_act _ _ _ _ _).rexp).integrable_of_hasCompactSupport
      (.of_compactSpace _)

theorem cube_lower (hβ : 0 ≤ β) (hij : i ≠ j) (hh : 0 ≤ h) (t : ℝ)
    {F : (DyadicTorus k → Spin N) → ℝ} (hF : Continuous F) (hl : ∀ σ, F σ ≤ ratio β i j h t k σ) :
    Real.exp (-(h*Fintype.card (DyadicTorus k))) *
        (∫ σ, F σ ∂(torusLaw N β (dyadicProjection k)).toMeasure) ≤
      Real.exp ((Fintype.card (DyadicTorus k):ℝ) * cubeGain β i j h t k) := by
  have hv : (Fintype.card (DyadicTorus k):ℝ) ≠ 0 := by positivity
  rw [cubeGain,mul_div_cancel₀ _ hv,Real.exp_log
    (div_pos (Cycle.cube_pos hβ hij h t k) (Cycle.cube_pos hβ hij 0 0 k)),
    cube_zero,integral_ratio hβ hij hh,integral_torusLaw,← mul_div_assoc,← integral_const_mul]
  apply div_le_div_of_nonneg_right _ (torusPartition_pos N β _).le
  refine integral_mono (((hF.mul (continuous_torusWeight N β _)).integrable_of_hasCompactSupport
    (.of_compactSpace _)).const_mul _) (ratio_integrable β i j h t k) ?_
  intro σ
  dsimp only
  rw [mul_left_comm]
  exact mul_le_mul (hl σ) (cost_le hh i β σ)
    (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (ratio_pos hβ hh _ _ _ _ _).le

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Pressure
end
