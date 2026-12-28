module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Signal.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Signal.Box
import Mathlib.Tactic.Linarith

/-! Even moments of the same translated magnetic reading in a
local free reference and in the original graph. Only the support
must fit in the volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match

open MeasureTheory StatisticalMechanics PhaseDiagram
open Scaling.Equator.Window.Ramp.Budget.Trial.Relay (FreeExterior)
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale
open Stress.Fixed Stress.Fixed.Construction
open NonGaussian (betaChi)
local notation "Ω" => SpinConfiguration 2

variable {ν μ π : State} {S : Finset Site} {w : Site → ℝ} {A : ℝ}

theorem magnetic_shift (S : Finset Site) (w : Site → ℝ) (i : Fin 2) (x : Site) (σ : Ω) :
    magnetic S w i (shift x σ) =
      Signal.field (move x S) (fun y => w (y-x)) i σ := by
  rw [magnetic_apply,Signal.field,move,Finset.sum_map]
  simp [shift]

theorem variance_shift (ν : State) (S : Finset Site) (w : Site → ℝ) (x : Site) :
    Signal.variance ν (move x S) (fun y => w (y-x)) = Signal.variance ν S w := by
  simp [Signal.variance,move,Finset.sum_map]

theorem moment (hν : IsFreeBoundaryState betaChi ν) (h : FreeExterior π S)
    (w : Site → ℝ) (i : Fin 2) (p : ℕ) :
    (∫ σ, Signal.field S w i σ ^ (2*p) ∂π.toMeasure) ≤
      p.factorial * Signal.variance ν S w ^ p := by
  rcases h with h | ⟨Λ,σ,hS,rfl⟩
  · rw [free_unique h hν]
    exact Signal.integral_even_le hν S w i p
  let F : C(Ω,ℝ) := ⟨_,(Signal.continuous_field S w i).pow (2*p)⟩
  have he (η : Pattern 2 Λ) :
      F (fillRegion Λ σ η) = F (fillRegion Λ (exterior 0) η) := by
    exact congrArg (· ^ (2*p)) (Signal.field_dependsOn S w i fun y hy => by
      simp [fillRegion,hS hy])
  refine le_trans (le_of_eq ?_) (Signal.integral_even_volume_le hν hS w i p)
  change (∫ τ, F τ ∂(volumeLaw betaChi Λ 0 σ).toMeasure) =
    ∫ τ, F τ ∂(volumeLaw betaChi Λ 0 (exterior 0)).toMeasure
  rw [integral_volumeLaw,integral_volumeLaw]
  exact congrArg (finiteExpectation _ _ _) (funext he)

theorem moment_shift (hν : IsFreeBoundaryState betaChi ν) {x : Site}
    (h : FreeExterior π (move x S)) (w : Site → ℝ) (i : Fin 2) (p : ℕ) :
    (∫ σ, magnetic S w i (shift x σ) ^ (2*p) ∂π.toMeasure) ≤
      p.factorial * Signal.variance ν S w ^ p := by
  simp_rw [magnetic_shift]
  exact (moment hν h _ i p).trans_eq (by rw [variance_shift])

theorem size_shift (hν : IsFreeBoundaryState betaChi ν) {x : Site}
    (hμ : FreeExterior μ (move x S)) (hπ : FreeExterior π (move x S))
    (hv : Signal.variance ν S w ≤ A) (i : Fin 2) :
    Size μ π (fun σ => magnetic S w i (shift x σ)) (2*A) := by
  have ha := Signal.variance_nonneg hν S w
  refine ⟨by linarith only [ha,hv],(moment_shift hν hμ w i 1).trans ?_,
    (moment_shift hν hπ w i 2).trans ?_⟩
  · norm_num
    linarith only [ha,hv]
  · norm_num [Nat.factorial]
    linarith only [pow_le_pow_left₀ ha hv 2,sq_nonneg A]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match
end
