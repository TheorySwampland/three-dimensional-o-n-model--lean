module

public import ONModel3D.StatisticalMechanics.Cylinder.Affinity.Fiber
public import ONModel3D.StatisticalMechanics.Cylinder.Separation.Result
public import ONModel3D.StatisticalMechanics.Cylinder.Chart.Frame

/-! Exact spherical disintegration of the translated trace and uniform damping away from the pole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Affinity

open MeasureTheory Facing Stationary Filter
open Vacuum (turn)
open Copy (combined)
open Direction (north layerMean)
open Cylinder.Frame (normal)
open Restriction (H)
open Character (haar)
open scoped InnerProductSpace ENNReal ComplexConjugate Topology

variable {N L d : ℕ+} {β ρ : ℝ} {m r : ℕ}

variable {R : Action N d}

theorem projection (hβ : 0 ≤ β) (hL : Even L.val) (hr : 0 < r) (hR : IsType R) (y : Square L) :
    Projected.F β (Vacuum.lead N L β) R (half L r) y =
      (Shape.theta N L β r : ℂ) * ∫ s, spherical β R r y s ∂sphereLaw N := by
  rw [oriented hβ hL hr hR y]
  congr 1
  let f := fun g : GroupO N => conj (LinearMap.trace ℂ _ (R g)) * (I β r g y : ℂ)
  have hc : Continuous f :=
    (Complex.continuous_conj.comp (Character.continuous_trace hR.2.1)).mul
      (Complex.continuous_ofReal.comp (continuous_I N β r y))
  have hp := Frame.split N
  have hi := hp.integrable_comp_of_integrable <|
    FixedCenter.Large.Charge.integrable_of_continuous _ hc
  rw [Function.comp_def] at hi
  change (∫ g, f g ∂haar (GroupO N)) = _
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hc.aestronglyMeasurable,
    integral_prod _ hi]
  exact integral_congr_ae (ae_of_all _ fun s => (fiber_eq β R r y (Frame.pick s)).symm)

theorem at_turn (β : ℝ) (hR : IsType R) (r : ℕ) (y : Square L) (a : Rotor.Field N) :
    spherical β R r y (Chart.point L a) =
      Model.K R (Rotor.turn L a) 1 (Local.test β r (Rotor.turn L a) y) :=
  spherical_column β hR r y _

theorem damping (h : Separation.Tail N β r) :
    ∃ C : ℝ, 0 < C ∧ ∃ b : ℝ, 0 < b ∧ ∀ᶠ L in Shape.widths,
      ∀ (d : ℕ+) (R : Action N d), IsType R → ∀ y : Square L, ∀ s : Spin N,
        ‖spherical β R r y s‖ ≤ C * Real.exp (-b * L.val * dist s (north N)^2) := by
  obtain ⟨C,hC,b,hb,hd⟩ := Separation.bound h
  refine ⟨C,hC,b,hb,?_⟩
  filter_upwards [hd] with L he d R hR y s
  have hs := he d R hR (Frame.pick s) y
  rw [Frame.pick_spec] at hs
  rw [spherical, fiber_test]
  exact hs

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Affinity
end
