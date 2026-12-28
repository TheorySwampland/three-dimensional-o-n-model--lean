module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance.Averaged
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Collar.Launch

/-! Both local estimates follow from centered estimates in a fixed
reference, without any comparison of inverse window densities. -/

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
open NonGaussian.Qualification (amplitude amplitude_pos)
open Plan.Scale

variable {p : ℕ} {A B : ℝ}

theorem local_power (i : Distance) (hν : IsFreeBoundaryState betaChi ν)
    (hp : Even p) (hp' : p ≠ 0) (ha : 0 ≤ A)
    {rate : ℕ → ℕ → ℝ} (h : i.AtCenter ν p A rate) (o : Site) (r d : ℕ)
    (hr : 1 ≤ r) (hd : 128 * r ≤ d) (hn : 0 ≤ rate r d) :
    (∫ σ, i.score betaChi (Collar.localLaw o d) (move o (box d)) (move o (box r)) σ ^ p
      ∂(Collar.localLaw o d).toMeasure) ≤ (12 * A * rate r d) ^ p := by
  have hf := FreeReference.local_box hν o (show 1 ≤ d by omega)
  have hs := cube_inside o (show r ≤ d by omega)
  rw [mul_assoc]
  exact i.centered_power (resamplesWindow_of_gibbs (free_isGibbs hν) _)
    (hf.inside _ hs).window (hf.invariant _ hs) (hf.inside _ le_rfl)
    hp hp' (mul_nonneg ha hn) (h o r d hr hd)

theorem estimates (hν : IsFreeBoundaryState betaChi ν) (hp : Even p) (hp' : p ≠ 0)
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hs : square.AtCenter ν p A (fun r d => ((r : ℝ) / d) ^ 2))
    (hv : variation.AtCenter ν p B (fun r d => amplitude ν d / amplitude ν r)) :
    Collar.Estimates ν p (12 * A) (12 * B) :=
  ⟨⟨by positivity, by positivity⟩,
    fun o r d hr hd => square.local_power hν hp hp' ha hs o r d hr hd (sq_nonneg _),
    fun o r d hr hd => variation.local_power hν hp hp' hb hv o r d hr hd
      (div_pos (amplitude_pos hν d) (amplitude_pos hν r)).le⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance
end
