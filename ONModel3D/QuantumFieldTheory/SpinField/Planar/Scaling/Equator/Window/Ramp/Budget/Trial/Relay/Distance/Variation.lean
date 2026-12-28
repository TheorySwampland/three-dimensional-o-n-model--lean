module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance.Fluctuation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Interpolate.Center

/-! High variation moments at one center follow by dyadic interpolation
between long differences and spatial averages. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance

open MeasureTheory StatisticalMechanics PhaseDiagram
open LayerBridge.Surface
open Angle
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)

variable {ν μ : ProbabilityMeasure (SpinConfiguration 2)}
    {D C S : Finset Site} {β : ℝ} {σ τ : SpinConfiguration 2}
open Plan.Scale
open Smoothing (K mass w)

variable {b s n r d p : ℕ} {o : Site} {A M : ℝ}
open NonGaussian.Qualification (amplitude)

theorem variation_center {α C : ℝ} (a : Growth ν α C) (hp : 1 ≤ p)
    (hA : 0 < A) (hM : 0 ≤ M)
    (hv : variation.Averaged ν (amplitude ν) (2 * p) A) (hl : Long ν (4 * p) M) :
    ∃ B : ℝ, 1 ≤ B ∧ variation.AtCenter ν p B (fun r d => amplitude ν d / amplitude ν r) := by
  let b := 4 * p
  have hb : 1 ≤ b := by unfold b; omega
  have hu := pointFactor_pos b
  obtain ⟨B,hB,he⟩ := Interpolate.center a hp (rfl : b = 4 * p)
    (show 0 ≤ 2 * pointFactor b by positivity) (mul_pos hu hA) (detailFactor M b)
  refine ⟨B,hB,?_⟩
  intro o r d hr hd
  let S (s : ℕ) := fluctuation ν r d o b (chosen b r s)
  let Z (s : ℕ) := detail ν r d o b (chosen b r s) (chosen b r (2 * s))
  have hj : move o (box r) ⊆ move o (box d) := cube_inside o (by omega)
  have hk (s) (hs : 1 ≤ s) (ht : 64 * b * s ≤ d) (σ) : S s σ ≤ 2 * pointFactor b :=
    fluctuation_upper a.free hb hd o (chosen_bounds b r hs).1
      ((Nat.mul_le_mul_left _ (chosen_bounds b r hs).2).trans ht) σ
  exact he (Collar.localLaw o d).toMeasure (S := S) (Z := Z) hr hd
    (variation.score_nonneg _ _ _ _)
    (variation.score_upper (resamplesWindow_of_gibbs (free_isGibbs a.free) _) hj)
    (fun _ _ _ => continuous_fluctuation _ _ _ _ _ _)
    (fun _ _ _ => fluctuation_nonneg _ _ _ _ _ _) hk
    (fun _ _ _ => continuous_detail _ _ _ _ _ _ _)
    (fun _ _ _ => detail_nonneg _ _ _ _ _ _ _)
    (fun m _ => telescope a.free r d o hb m)
    (fun _ _ _ => detail_le _ _ _ _ _ _ _)
    (fun _ hs ht => hl.chosen_step a.free hM hb hr hd o hs ht)
    (fun _ hs ht hq => chosen_power a.free hv hb hr o hs ht hq)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance
end
