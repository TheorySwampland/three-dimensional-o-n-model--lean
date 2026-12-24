module

public import ONModel3D.StatisticalMechanics.Stiffness.Statement
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Orthogonal
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Orbit

/-! Rotating a state rotates the axis of its spin spectrum and keeps the
amplitude. The spin kernel of the rotated state is the old kernel evaluated on
the inversely rotated components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness

open Filter MeasureTheory PhaseDiagram
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β A : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {e : Spin N}
  (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N)

theorem spinKernel_rotate (u v : SpinSpace N) :
    spinKernel (rotateLaw U ν) u v = spinKernel ν (U.symm u) (U.symm v) := by
  funext x
  have hc (w : SpinSpace N) (y : Site) : Continuous fun σ : SpinConfiguration N =>
      ⟪w, (σ y).val - magnetization (rotateLaw U ν)⟫_ℝ :=
    continuous_const.inner ((continuous_spin N y).sub continuous_const)
  refine (integral_map (rotateConfig U).measurable.aemeasurable
    ((hc u 0).mul (hc v x)).aestronglyMeasurable).trans ?_
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have h (w : SpinSpace N) (y : Site) :
      ⟪w, (rotateConfig U σ y).val - magnetization (rotateLaw U ν)⟫_ℝ =
        ⟪U.symm w, (σ y).val - magnetization ν⟫_ℝ := by
    rw [magnetization_rotate, ← U.inner_map_map (U.symm w), U.apply_symm_apply, map_sub]
    rfl
  exact congrArg₂ (· * ·) (h u 0) (h v x)

theorem HasSpinSymbols.rotate (h : HasSpinSymbols ν) : HasSpinSymbols (rotateLaw U ν) := by
  intro u v
  rw [spinKernel_rotate]
  exact h _ _

theorem HasSpinAmplitude.rotate (h : HasSpinAmplitude ν e A) :
    HasSpinAmplitude (rotateLaw U ν) (rotatePoint U e) A := by
  intro u v
  obtain ⟨F, hF, hl⟩ := h (U.symm u) (U.symm v)
  refine ⟨F, ?_, ?_⟩
  · change HasSymbol (spinKernel (rotateLaw U ν) u v) 0 F
    rw [spinKernel_rotate]
    exact hF
  · have hr (w : SpinSpace N) : ⟪w, (rotatePoint U e).val⟫_ℝ = ⟪U.symm w, e.val⟫_ℝ := by
      rw [← U.inner_map_map (U.symm w), U.apply_symm_apply]
      rfl
    rw [hr, real_inner_comm v (rotatePoint U e).val, hr, ← real_inner_comm (U.symm v)]
    rw [U.symm.inner_map_map] at hl
    exact hl

theorem hasSpinAmplitude_rotate_iff :
    HasSpinAmplitude (rotateLaw U ν) (rotatePoint U e) A ↔ HasSpinAmplitude ν e A := by
  refine ⟨fun h => ?_, fun h => h.rotate U⟩
  have hr := h.rotate U.symm
  rw [rotateLaw_symm] at hr
  have he : rotatePoint U.symm (rotatePoint U e) = e := Subtype.ext (U.symm_apply_apply e.val)
  rwa [he] at hr

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness
end
