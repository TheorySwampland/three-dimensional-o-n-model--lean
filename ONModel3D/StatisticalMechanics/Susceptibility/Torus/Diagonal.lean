module

public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Energy
public import ONModel3D.StatisticalMechanics.Susceptibility.Probe.Basic
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Site.Sphere
public import ONModel3D.StatisticalMechanics.Stiffness.Mark.Angle

/-! The on-site transverse variance stays uniformly positive in both choices of background. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Torus

open MeasureTheory LeeYang
open ExternalField.Decay (continuous_coord)
open FixedCenter.Moderate.Site (integral_sq sphere_integrable)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {D : ℝ} (A : Frame N V E D)


def floor (N : ℕ+) (D : ℝ) : ℝ := 1 / (N : ℕ) * Real.exp (-(2 * |6*D| + 4))

theorem floor_pos (N : ℕ+) (D : ℝ) : 0 < floor N D :=
  mul_pos (one_div_pos.mpr (by exact_mod_cast N.pos)) (Real.exp_pos _)

theorem diagonal {f : V → ℝ} (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (x : V) :
    floor N D ≤ A.T f x x := by
  let F (σ : V → Spin N) := (σ x).val A.j ^ 2 * Real.exp (A.action f σ)
  have hF : Continuous F := ((continuous_coord x A.j).pow 2).mul (Probe.continuous_action A f).rexp
  have hF' : Integrable F (prior V N) := hF.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hr := (Stiffness.Mark.measurePreserving_update (V := V) (sphereLaw N) x).integrable_comp_of_integrable hF'
  simp only [Frame.T,mean,← sq]
  rw [le_div_iff₀ (LeeYang.partition_pos (Probe.continuous_action A f)), LeeYang.partition, ← integral_const_mul]
  change _ ≤ ∫ σ, F σ ∂prior V N
  rw [Stiffness.Mark.integral_resample (sphereLaw N) x hF']
  refine integral_mono (((Probe.continuous_action A f).rexp.integrable_of_hasCompactSupport
    (.of_compactSpace _)).const_mul _) hr.integral_prod_left ?_
  intro σ
  dsimp only
  rw [floor, ← integral_sq A.j, mul_assoc, ← integral_mul_const]
  have hc : Continuous fun t : Spin N => F (Function.update σ x t) :=
    hF.comp (continuous_const.update x continuous_id)
  refine integral_mono ((sphere_integrable (((EuclideanSpace.proj A.j).continuous.comp continuous_subtypeVal).pow 2)).mul_const _)
    (sphere_integrable hc) ?_
  intro t
  dsimp only [F]
  rw [Function.update_self, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
  rw [neg_add_le_iff_le_add]
  exact Average.action_change A hf x _ _ fun y hy => (Function.update_of_ne hy _ _).symm

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Torus
end
