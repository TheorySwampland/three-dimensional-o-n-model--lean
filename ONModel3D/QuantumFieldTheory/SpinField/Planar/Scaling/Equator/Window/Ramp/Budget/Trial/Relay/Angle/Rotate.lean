module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Angle.Slice
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Stabilizer
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.FreeVolume
import ONModel3D.StatisticalMechanics.PhaseDiagram.Influence

/-! A simultaneous rotation leaves each normalized window channel
unchanged for either free reference. The inverse phase is used when the
inner table, instead of the exterior, is aligned. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Angle

open MeasureTheory StatisticalMechanics PhaseDiagram
open LayerBridge.Exterior (read)

variable {β : ℝ} {C D Λ : Finset Site} {μ : ProbabilityMeasure (SpinConfiguration 2)}

theorem conditional_rotate (β : ℝ) (C : Finset Site) (U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2)
    (σ : SpinConfiguration 2) (y : Pattern 2 C) :
    conditionalDensity β C (rotateConfig U σ) (rotatePattern U C y) =
      conditionalDensity β C σ y := by
  change weight β C (U ∘ fun x => (σ x).val) (rotatePattern U C y) /
    normal β C (rotateConfig U σ) = _
  rw [rotate_weight, normal_rotate]
  rfl

theorem window_rotate (β : ℝ) (C : Finset Site) (U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2)
    (μ : ProbabilityMeasure (SpinConfiguration 2)) (y : Pattern 2 C) :
    windowDensity 2 C (β,rotateLaw U μ) (rotatePattern U C y) =
      windowDensity 2 C (β,μ) y := by
  have hc : Continuous fun σ => conditionalDensity β C σ (rotatePattern U C y) :=
    (continuous_conditionalDensity 2 C).comp
      ((continuous_const.prodMk continuous_id).prodMk continuous_const)
  rw [windowDensity_apply, windowDensity_apply, rotateLaw, ProbabilityMeasure.toMeasure_map,
    integral_map (rotateConfig U).measurable.aemeasurable hc.aestronglyMeasurable]
  simp only [conditional_rotate]

/-- Rotation symmetry of the original marginal at the chosen window.
No extension of the exterior spins is prescribed. -/
def Invariant (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2)) (C : Finset Site) : Prop :=
  ∀ (U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) (y : Pattern 2 C),
    windowDensity 2 C (β,μ) (rotatePattern U C y) = windowDensity 2 C (β,μ) y

theorem Invariant.full (hμ : IsFreeBoundaryState β μ) (C : Finset Site) :
    Invariant β μ C := by
  intro U y
  simpa only [rotate_free U hμ] using window_rotate β C U μ y

theorem Invariant.local_free (β : ℝ) (h : neighborhood C ⊆ Λ) :
    Invariant β (XY.freeLaw β Λ) C := by
  intro U y
  let F (x : Pattern 2 C) : C(SpinConfiguration 2, ℝ) :=
    ⟨fun σ => conditionalDensity β C σ x, (continuous_conditionalDensity 2 C).comp
      ((continuous_const.prodMk continuous_id).prodMk continuous_const)⟩
  let H (x : Pattern 2 C) (η : Pattern 2 Λ) := F x (fillRegion Λ XY.aligned η)
  have hz : U ∘ (0 : Site → SpinSpace 2) = 0 := funext fun _ => U.map_zero
  have he := rotate_expectation U β Λ 0 (H (rotatePattern U C y))
  rw [hz] at he
  have hxy (η : Pattern 2 Λ) : H (rotatePattern U C y) (rotatePattern U Λ η) = H y η := by
    have hw (i : Site) (hi : i ∈ neighborhood C) :
        fillRegion Λ XY.aligned (rotatePattern U Λ η) i =
          rotateConfig U (fillRegion Λ XY.aligned η) i := by
      rw [← rotate_fill]
      simp [fillRegion, h hi]
    refine Eq.trans ?_ (conditional_rotate β C U (fillRegion Λ XY.aligned η) y)
    simp only [H, F, ContinuousMap.coe_mk, conditionalDensity, weight_eq_of_neighborhood hw]
  simp only [hxy] at he
  change (∫ σ, F (rotatePattern U C y) σ ∂(volumeLaw β Λ 0 XY.aligned).toMeasure) =
    ∫ σ, F y σ ∂(volumeLaw β Λ 0 XY.aligned).toMeasure
  rw [integral_volumeLaw, integral_volumeLaw]
  exact he

theorem Invariant.channel_rotate (h : Invariant β μ C) (D : Finset Site)
    (U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) (σ : SpinConfiguration 2) (y : Pattern 2 C) :
    channel β μ D C (rotateConfig U σ) (rotatePattern U C y) = channel β μ D C σ y := by
  unfold channel LayerBridge.Exterior.ratio
  dsimp only
  rw [← rotate_updateLaw, window_rotate, h U]

theorem Invariant.constant (h : Invariant β μ C) (D : Finset Site)
    (σ : SpinConfiguration 2) (u : Spin 2) :
    channel β μ D C σ (fun _ => u) =
      channel β μ D C (turn (XY.point u)⁻¹ σ) (aligned C) := by
  let U := XY.spinMul (XY.point u)⁻¹
  have hu : rotatePattern U C (fun _ => u) = aligned C := by
    funext i
    apply XY.point.injective
    change XY.point (rotateSpin U u) = XY.point XY.axis
    rw [XY.point_rotate, inv_mul_cancel, XY.point_axis]
  rw [turn_rotate, ← hu]
  exact (h.channel_rotate D U σ _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Angle
end
