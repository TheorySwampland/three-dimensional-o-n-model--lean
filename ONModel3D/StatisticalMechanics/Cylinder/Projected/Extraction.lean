module

public import ONModel3D.StatisticalMechanics.Cylinder.Projected.Definition
import Mathlib.Tactic

/-! Spatial Fourier extraction commutes with Haar integration. At each
energy the resulting character integral is the multiplicity of the block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Projected

open MeasureTheory Energy
open Spectral (level)
open LinearMap (trace)
open scoped ComplexConjugate

variable {N d L : ℕ+} {R : Action N d} {β b E : ℝ}

theorem extract_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (p : Option Momentum) {f : X → Square L → ℂ} (hi : ∀ y, Integrable (fun x => f x y) μ) :
    extract p (fun y => ∫ x, f x y ∂μ) = ∫ x, extract p (f x) ∂μ := by
  cases p with
  | none => rfl
  | some k =>
    simp only [extract, Copy.coeff]
    rw [integral_const_mul,integral_finsetSum _ (fun y _ => (hi y).const_mul _)]
    simp_rw [integral_const_mul]

theorem continuous_summand (hb : 0 < b) (hR : IsType R) (y : Square L) :
    Continuous fun g => summand β b R E g y := by
  have := Spectral.finite_level N L β hb E
  exact (Complex.continuous_conj.comp (Character.continuous_trace (A := fun g => R g)
    hR.2.1)).mul (Character.continuous_trace (V := level N L β b E)
    (A := fun g => Character.action N L β b E g * Copy.pull N L β b E y)
    (fun x => Character.continuous_action (Copy.pull N L β b E y x)))

theorem integrable_summand (hb : 0 < b) (hR : IsType R) (y : Square L) :
    Integrable (fun g => summand β b R E g y) (Character.haar (GroupO N)) :=
  (continuous_summand hb hR y).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem extract_summand (hb : 0 < b) (R : Action N d) (L : ℕ+) (p : Option Momentum)
    (g : GroupO N) :
    extract p (summand (L := L) β b R E g) =
      conj (trace ℂ _ (R g)) * trace ℂ _ (Copy.restricted N L β b E p g) := by
  unfold summand
  rw [extract_mul]
  cases p with
  | none =>
    have h : Copy.pull N L β b E 0 = 1 := LinearMap.ext Copy.pull_zero
    simp only [extract,h,mul_one,Copy.trace_none hb]
  | some k => rw [Copy.trace_restricted hb]; rfl

theorem extract_component (hb : 0 < b) (hR : IsType R) (L : ℕ+) (p : Option Momentum) :
    extract p (component (L := L) β b R E) =
      (Module.finrank ℂ (copies β b L R p {E}) : ℂ) := by
  unfold component
  rw [extract_integral p (f := summand β b R E) (integrable_summand hb hR)]
  simp_rw [extract_summand hb]
  exact Character.block_rank hR L β hb E p

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Projected
end
