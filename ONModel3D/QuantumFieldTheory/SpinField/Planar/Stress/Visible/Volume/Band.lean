module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Volume.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Band

/-!
# Finite rank of the low energy band from dense tests
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Volume

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Insertion.Radial
open scoped InnerProductSpace
open Filter

variable {X : Type*} {G : ScalarStressKernel 2 (Fin 2)} {Δ p a b C : ℝ}
    {F : X → Space G Δ} {rate : ℕ → ℝ}

theorem band_lower (hc : G.IsConformal (fun _ => Δ)) (ho : BoundedOrbit G Δ)
    (p : ℝ) : Lower (Band G Δ p) p :=
  fun _ hv _ ht f => band_estimate hc ho hv ht f

/-- The contraction may start at any fixed initial radius. -/
theorem finiteDimensional (hc : G.IsConformal (fun _ => Δ)) (ho : BoundedOrbit G Δ)
    (ha : UnitRadius a) (hb : UnitRadius b)
    (hF : Dense (Submodule.span ℝ (Set.range F) : Set (Space G Δ)))
    (hu : Upper F a b rate) (hr : ∀ᶠ k in atTop, rate k < b^(p * (k : ℝ))) :
    FiniteDimensional ℝ (Band G Δ p) := by
  apply hu.finite hc ho ha hb hF (band_lower hc ho p)
  simpa only [Real.rpow_mul_natCast hb.1.le] using hr

/-- Factorial decay controls the dimension uniformly in the cutoff. -/
theorem dimension (hc : G.IsConformal (fun _ => Δ)) (ho : BoundedOrbit G Δ)
    (ha : UnitRadius a) (hb : UnitRadius b) (hC : 0 < C)
    (hF : Dense (Submodule.span ℝ (Set.range F) : Set (Space G Δ)))
    (hu : Upper F a b (fun k => C^k / Real.sqrt (k.factorial : ℝ))) (p : ℝ) :
    FiniteDimensional ℝ (Band G Δ p) ∧
      (Module.finrank ℝ (Band G Δ p) : ℝ) ≤ Real.exp 1 * C^2 / (b^p)^2 :=
  hu.count hc ho ha hb hC hF (band_lower hc ho p)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Volume
end
