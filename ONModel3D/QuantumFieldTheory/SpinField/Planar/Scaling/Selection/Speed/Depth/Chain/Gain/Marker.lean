module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Projection
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith

/-! Uniform constants for the signed marker decomposition in a
neighborhood of the physical sine experiment. Neither the incoming
velocity nor the auxiliary coarse windows enter the choices. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain

open Critical MeasureTheory StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction
open Equator.Window.Ramp.Budget.Plan.Scale
open Thermal.Exclusion.Wall.Prediction (Pin pin)
open NonGaussian (betaChi)
open Recovery.Layer.Match
open Selection.Observation.Estimate

variable {ν : State} {α C K A B ε : ℝ} {ψ : RealTest}

theorem signed_marker (r : Rates ν K A B) (g : Growth ν α C)
    (h₀ : 0 < ψ 0) (hn : ∀ x, 0 ≤ ψ x) (he : 0 < ε) :
    ∃ t₀ > (0:ℝ), ∀ t ∈ Set.Ioc (0:ℝ) t₀, ∃ δ M : ℝ, 0 < δ ∧ 1 ≤ M ∧
      ∀ {l : ℕ}, 1 ≤ l → ∀ Y : Fin 2 → Observable,
        VectorTest (box l) Y → (∀ j σ, |Y j σ| ≤ 1) →
        (∫ σ, |Y 0 σ - ε * Real.sin (t *
          Recovery.Layer.Match.magnetic (box l) (Stair.window ν l ψ) 0 σ)| ∂ν.toMeasure) ≤ δ →
        (∀ R, l ≤ R → ∀ i, prediction (Y i) R ≤ M * (leg ν R / leg ν l)) ∧
        ∀ X : Fin 2 → Observable, VectorTest (box l) X → ∀ d ≥ (0:ℝ),
          (∀ i, prediction (X i) l ≤ d) →
          ∃ γ, |γ| ≤ M*d ∧ ∀ R, l ≤ R → ∀ i,
            prediction (X i - γ • Y i) R ≤ M*d * Single.price ν α l R := by
  obtain ⟨H,hH,hp⟩ := pin Current.bounded_twist
  obtain ⟨U,hU,hu⟩ := Single.prediction_bound g
  obtain ⟨P,hP,hs⟩ := Single.center_upper g hH hp
  obtain ⟨t₀,ht₀,h⟩ := marker_charge r g hu h₀ hn he
  refine ⟨t₀,ht₀,fun t ht => ?_⟩
  obtain ⟨δ,a,hδ,ha,hcal⟩ := h t ht
  let M := max 1 (max ((1+P)*U) (max (U/a) (U + U/a*U)))
  refine ⟨δ,M,hδ,le_max_left ..,?_⟩
  intro l hl Y hy hb hnear
  obtain ⟨b,hb,hY⟩ := hcal l l hl le_rfl (by omega) Y hy hb hnear
  constructor
  · intro R hr i
    refine (marker_bound g hl hr hy (hY R hr) hP
      (Single.spin_upper hs (hl.trans hr)) i).trans ?_
    exact mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..))
      (div_pos (leg_pos g.free R) (leg_pos g.free l)).le
  intro X hx d hd hX
  obtain ⟨γ,hγ,hres⟩ := signed_charge g hl hU hu hx hy ha hb hY hd hX
  have hm : max (U/a) (U + U/a*U) ≤ M := (le_max_right ..).trans (le_max_right ..)
  refine ⟨γ,hγ.trans (mul_le_mul_of_nonneg_right ((le_max_left ..).trans hm) hd),?_⟩
  intro R hr i
  exact (hres R hr i).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((le_max_right ..).trans hm) hd)
    (Single.price_pos g.free α hl (hl.trans hr)).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain
