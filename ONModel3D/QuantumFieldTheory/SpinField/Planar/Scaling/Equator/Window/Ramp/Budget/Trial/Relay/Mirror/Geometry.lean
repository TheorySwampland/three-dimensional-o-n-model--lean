module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Mirror.Limit
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-! Reflect the right family at the integer plane used by the shell.
Its support lies in the translated cube centered at twice the
height. The comparison radius is half that height. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Mirror

open MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Qualification (amplitude)
open Stress.Fixed
open Plan.Scale (State Growth)
open Smoothing.Spacing (Family Mirrors)

variable {ν : State} {α C B : ℝ} {k r d h : ℕ} {x : Site} {ι : Type} [Fintype ι]
    {X Y : ι → Observable}
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open Pressure (box_mem_iff)
open Shell (mirror)

private def center (h : ℕ) : Site := Pi.single 2 (↑(2 * h : ℕ))

private theorem apart (h : ℕ) : 4 * ((h / 2 : ℕ) : ℝ) ≤ ‖center h‖ := by
  rw [center, Pi.norm_single, Int.norm_natCast]
  exact_mod_cast (show 4 * (h / 2) ≤ 2 * h by omega)

private theorem reflected_mem (h : ℕ) {y : Site} (hy : y ∈ box r) :
    axisReflection 2 (2 * h) y ∈ move (center h) (box r) := by
  let z := axisReflection 2 (2 * h) y
  change z ∈ _
  rw [show z = center h + (z - center h) by abel, mem_move, box_mem_iff]
  rw [box_mem_iff] at hy
  intro i
  have hi := hy i
  by_cases he : i = 2
  · subst i
    simp only [Pi.sub_apply, z, axisReflection, Function.update_self, center, Pi.single_eq_same]
    omega
  simp only [Pi.sub_apply, z, axisReflection, Function.update_of_ne he, center,
    Pi.single_eq_of_ne he, sub_zero]
  exact hi

theorem Finite.reflected (a : Finite ν k B) (hν : IsFreeBoundaryState betaChi ν)
    (hr : 1 ≤ r) (hh : 2 * k * r ≤ h) (hX : Family ν r X) :
    ∑ i, mirror ν (X i) h ≤ B * (amplitude ν (h / 2) / amplitude ν r) := by
  let Y (i : ι) (σ : SpinConfiguration 2) := X i (σ ∘ axisReflection 2 (2 * h))
  have hc : Continuous fun σ : SpinConfiguration 2 => σ ∘ axisReflection 2 (2 * h) :=
    continuous_pi fun _ => continuous_apply _
  have hY (i : ι) : Continuous (Y i) := (hX.continuous i).comp hc
  have hl (i : ι) : DependsOn (Y i) (move (center h) (box r) : Set Site) := by
    intro σ τ he
    exact hX.localize i (fun j hj => he _ (reflected_mem h hj))
  have he (i : ι) (σ) : Y i (rotateConfig (XY.spinMul (-1)) σ) = Y i σ :=
    hX.even i (σ ∘ axisReflection 2 (2 * h))
  rw [mul_assoc] at hh
  refine le_trans ?_ (a.limit hν hr (by omega : k * r ≤ h / 2) (apart h) hX hY hl he
    (fun σ => hX.bound (σ ∘ axisReflection 2 (2 * h))))
  exact Finset.sum_le_sum fun _ _ => Real.sqrt_le_sqrt (le_abs_self _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Mirror
end
