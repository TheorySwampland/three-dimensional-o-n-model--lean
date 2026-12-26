module

public import ONModel3D.StatisticalMechanics.Cylinder.Model.Comparison
public import ONModel3D.StatisticalMechanics.Cylinder.Model.Tolerance
public import ONModel3D.StatisticalMechanics.Cylinder.Regularize.Result

/-! The determinant model of the transverse oscillators. The Gaussian
character integral converges to the translated oscillator sum with
the Casimir shift, uniformly in translations and growing internal types. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Model

open Filter MeasureTheory
open Restriction (H)
open Character (haar)
open scoped ComplexConjugate InnerProductSpace

variable {N d L : ℕ+} {R : Action N d} {r n : ℕ} {ρ c B ε : ℝ}

theorem bound (hR : IsType R) (hr : 0 < r) (g : GroupO N) (y : Square L) :
    ‖K R g 1 (Fock.partition r (Fock.translation y))‖ ≤ Real.exp (Shape.d N * Shape.B r) :=
  Regularize.partition_bound hR hr g y

theorem bound_G (hR : IsType R) (hr : 0 < r) (y : Square L) (a : Rotor.Field N) :
    ‖G R r y a‖ ≤ Real.exp (Shape.d N * Shape.B r) :=
  bound hR hr _ y

theorem limit (N : ℕ+) (hρ : 0 < ρ) (hr : 0 < r) (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ L : ℕ+ in atTop, ∀ (d : ℕ+) (R : Action N d), IsType R →
      DegreeLE R (B * Real.sqrt L.val) → ∀ c : ℝ, HasCasimir R c → ∀ y : Square L,
        ‖(∫ a, G R r y a ∂Rotor.law N r ρ) -
          (Real.exp (-(r:ℝ) * shift ρ c L) : ℂ) * Energy.translated R r y‖ < ε :=
  of_smoothing N hρ hr hB hε (Regularize.partition N hr (by positivity))

theorem uniform (N : ℕ+) (hρ : 0 < ρ) (hr : 0 < r) (hB : 0 < B) (hε : 0 < ε) :
    Uniformly N B fun L _ R c _ => ∀ y : Square L,
      ‖(∫ a, G R r y a ∂Rotor.law N r ρ) -
        (Real.exp (-(r:ℝ) * shift ρ c L) : ℂ) * Energy.translated R r y‖ < ε := by
  filter_upwards [limit N hρ hr hB hε] with L hL _ d R hR hD c hc _ _ y
  exact hL d R hR hD c hc y

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Model
end
