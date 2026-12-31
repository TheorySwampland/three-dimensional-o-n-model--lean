module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Definition
import Mathlib.Tactic.Ring

/-! Projecting the trial observable onto the spin-odd and mirror-odd sector
leaves every test in that sector fixed. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic

open QuantumFieldTheory.SpinField.Planar.Stress.Fixed
open Construction.Displacement
open PhaseDiagram (rotateConfig)

variable {X : Observable} {r : ℕ}

theorem project_fixed (h : Test r X) : project X = X := by
  have hs : (1/2 : ℝ) • (X - X ∘ rotateConfig (LinearIsometryEquiv.neg ℝ)) = X := by
    funext σ
    have he := h.spin σ (rotateConfig (LinearIsometryEquiv.neg ℝ) σ) (fun _ => rfl)
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Function.comp_apply, he]
    ring
  rw [project, hs]
  funext σ
  change (1/2 : ℝ) * (X σ - X (σ ∘ Fold.M)) = _
  rw [show X (σ ∘ Fold.M) = -X σ from h.base.odd σ]
  ring

theorem project_sub (X Y : Observable) : project (X-Y) = project X - project Y := by
  funext σ
  simp only [project, Fold.skew, Fold.flip, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
    Function.comp_apply]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic
