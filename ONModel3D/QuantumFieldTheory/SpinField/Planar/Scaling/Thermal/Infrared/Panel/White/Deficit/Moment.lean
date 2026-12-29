module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Deficit.Moment.Start
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower.Center

/-! Turn the finite-row first price into a bound for every moment of
the actual angular deficit. Both tests use the row's own free state. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Surface
open Equator.Window Equator.Window.Ramp.Budget.Trial
open Equator.Window.Ramp.Budget.Trial.Relay
open NonGaussian.Qualification (amplitude)

theorem deficit_moment (ht : Current.BoundedTwist) (p : ℕ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (b : Length.Band) (o : Site) (l d : ℕ), 1 ≤ l → l ≤ d →
      (8:ℝ)*d*m b ≤ 1 →
      let ν := XY.freeState b
      let D := move o (box d)
      let F := move o (box l)
      (∫ σ, (1-fraction b ν D F σ)^p ∂ν.toMeasure) ≤
        (C * (amplitude ν d / amplitude ν l))^p := by
  obtain ⟨K,hK,hrow⟩ := deficit_first ht
  obtain ⟨C,hC,hm⟩ := center ht hK (by norm_num : 0 < (3:ℝ)/2) (by norm_num) p hp
  refine ⟨C,hC,?_⟩
  intro b o l d hl hd hw ν D F
  obtain ⟨hs,hf⟩ := hrow b l d hl hd hw
  have h := hm hs (local_deficit b) hl hd hf o
  have hb := (Length.in_band b.property).1.le
  have hν := XY.freeState_free hb
  have hi := Angle.Invariant.full hν F
  have hc : F ⊆ D := cube_inside o hd
  have hu := (inRegion_of_gibbs (free_isGibbs hν) D F hc).window
  have hp' := Probe.positive ht b o l d hl hd hw
  simp only [Scale.charge,min_self,min_eq_left hd] at h
  have he (σ) : (1-fraction b ν D F σ)^p = Deficit.loss b D F σ ^ p :=
    congrArg (fun t : ℝ => t^p) (Deficit.loss_eq hb hi hu hc hp' σ).symm
  rw [show (fun σ => (1-fraction b ν D F σ)^p) =
      (fun σ => Deficit.loss b D F σ ^ p) from funext he]
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower
end
