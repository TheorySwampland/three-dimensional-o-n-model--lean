module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Relay.Collar.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Deficit.Moment.Start

/-! The even loss and the angular deficit keep their full-state
normalization when integrated against a finite free volume. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Relay.Collar

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Surface
open Equator.Window.Ramp.Budget.Trial.Relay
open Equator.Window.Ramp.Budget.Trial.Relay.Angle (evenLoss)
open NonGaussian.Qualification (amplitude)
open Infrared.Panel.White Infrared.Panel.White.Tower

theorem square_finite (ht : Current.BoundedTwist) (p : ℕ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (b : Length.Band) (o : Site) (l d : ℕ), 1 ≤ l → l ≤ d →
      ∀ {Λ : Finset Site}, move o (box (128*d)) ⊆ Λ → ∀ ξ : SpinConfiguration 2,
      (∫ σ, evenLoss b (XY.freeState b) (move o (box d)) (move o (box l)) σ ^ p
        ∂(volumeLaw b Λ 0 ξ).toMeasure) ≤ (C * (((l:ℝ)/d)^2))^p := by
  obtain ⟨δ,K,hδ,hδ',hK,hf⟩ := square_first ht
  have hd := zero_lt_two.trans hδ
  obtain ⟨C,hC,h⟩ := center_finite ht hK hd hδ' p hp
  refine ⟨C,hC,fun b o l d hl hld Λ hΛ ξ => ?_⟩
  have hs := Scale.weaken (Scale.decay_scale hd hδ') hK
  refine (h hs (local_square b) hl hld (hf b l d hl) o hΛ ξ).trans ?_
  have hr : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  have hr' : 0 < (d:ℝ) := Nat.cast_pos.mpr (hl.trans hld)
  have hC' := zero_lt_one.trans_le hC
  refine pow_le_pow_left₀ (mul_nonneg hC'.le
    (div_pos (hs.positive d (hl.trans hld)) (hs.positive l hl)).le) ?_ p
  refine mul_le_mul_of_nonneg_left ?_ hC'.le
  rw [Scale.decay_ratio hl (hl.trans hld),Real.rpow_neg (by positivity),← Real.inv_rpow
    (by positivity),inv_div,← Real.rpow_two]
  exact Real.rpow_le_rpow_of_exponent_ge (div_pos hr hr')
    ((div_le_one hr').mpr (Nat.cast_le.mpr hld)) hδ.le

theorem deficit_finite (ht : Current.BoundedTwist) (p : ℕ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (b : Length.Band) (o : Site) (l d : ℕ), 1 ≤ l → l ≤ d →
      (8:ℝ)*d*m b ≤ 1 → ∀ {Λ : Finset Site}, move o (box (128*d)) ⊆ Λ →
      ∀ ξ : SpinConfiguration 2,
      let ν := XY.freeState b
      let D := move o (box d)
      let F := move o (box l)
      (∫ σ, (1-fraction b ν D F σ)^p ∂(volumeLaw b Λ 0 ξ).toMeasure) ≤
        (C * (amplitude ν d / amplitude ν l))^p := by
  obtain ⟨K,hK,hrow⟩ := deficit_first ht
  obtain ⟨C,hC,hm⟩ := center_finite ht hK (by norm_num : 0 < (3:ℝ)/2) (by norm_num) p hp
  refine ⟨C,hC,?_⟩
  intro b o l d hl hd hw Λ hΛ ξ ν D F
  obtain ⟨hs,hf⟩ := hrow b l d hl hd hw
  have h := hm hs (local_deficit b) hl hd hf o hΛ ξ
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Relay.Collar
