module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Rotation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Exchange

/-! The quarter-turn average is self-adjoint under the original Gibbs
state. The same statement covers measurable bounded tests without a common
supremum across the lattice scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open Stress.Fixed (Observable)

variable {X Y : Observable}

theorem orbit_invariant (X : Observable) (σ : SpinConfiguration 2) :
    orbit X (turn σ) = orbit X σ := by
  rw [orbit_apply,orbit_apply,turn_four]
  ring

theorem integral_rotate (X : Observable) :
    (∫ σ, rotate X σ ∂vacuum) = ∫ σ, X σ ∂vacuum :=
  turn_preserving.integral_comp turn.measurableEmbedding X

theorem integral_orbit (hX : IsBoundedObservable X) :
    (∫ σ, orbit X σ ∂vacuum) = ∫ σ, X σ ∂vacuum := by
  have h₁ := rotate_bounded hX
  have h₂ := rotate_bounded h₁
  have h₃ := rotate_bounded h₂
  simp only [orbit,Pi.smul_apply,smul_eq_mul,integral_const_mul]
  rw [integral_add' (((hX.add h₁).add h₂).integrable _) (h₃.integrable _),
    integral_add' ((hX.add h₁).integrable _) (h₂.integrable _),
    integral_add' (hX.integrable _) (h₁.integrable _)]
  simp only [integral_rotate]
  ring

theorem orbit_fixed (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y)
    (hy : ∀ σ, Y (turn σ) = Y σ) :
    (∫ σ, orbit X σ * Y σ ∂vacuum) = ∫ σ, X σ * Y σ ∂vacuum := by
  refine Eq.trans ?_ (integral_orbit (hX.mul hY))
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [orbit_apply,hy]
  ring

theorem orbit_dual (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y) :
    (∫ σ, X σ * orbit Y σ ∂vacuum) = ∫ σ, orbit X σ * Y σ ∂vacuum := by
  rw [← orbit_fixed hX (orbit_bounded hY) (orbit_invariant _)]
  simpa only [mul_comm] using orbit_fixed hY (orbit_bounded hX) (orbit_invariant _)

theorem average_dual {Y : Wall.Observable} (hX : IsBoundedObservable X) :
    (∫ σ, X σ * average Y σ ∂vacuum) = ∫ σ, orbit X σ * Y σ ∂vacuum := by
  rw [← orbit_eq]
  exact orbit_dual hX (.of_continuous Y.continuous)

theorem average_pair (p : Wall.Pair) :
    (∫ σ, (averaged p).source σ ∂vacuum) = ∫ σ, average p.X σ * p.Y σ ∂vacuum := by
  change (∫ σ, average p.X σ * average p.Y σ ∂vacuum) = _
  rw [average_dual (.of_continuous (average p.X).continuous),← orbit_eq]
  exact integral_congr_ae (.of_forall fun σ => by
    simp only [orbit_apply (orbit p.X),orbit_invariant]; ring)

theorem error_averaged (p : Wall.Pair) : error (averaged p) = 0 := by
  simp [error,averaged_invariant]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing
