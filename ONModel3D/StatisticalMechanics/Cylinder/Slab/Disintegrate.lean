module

public import ONModel3D.StatisticalMechanics.Cylinder.Slab.Splice
import Mathlib.Tactic

/-! Disintegrate a window under its product reference measure into the
two equally long outer windows and the unused coordinates in the gap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Slab

open Filter MeasureTheory Stationary
open FixedCenter.Large
open scoped Topology ComplexConjugate InnerProductSpace

variable {N L : ℕ+} {β : ℝ} {m n k d a u : ℕ}

theorem integral_append_swap {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] (μ : Measure X) [IsProbabilityMeasure μ]
    {F : (Fin (m+n) → X) → ℝ} (hF : Continuous F) :
    (∫ s, F s ∂Measure.pi (fun _ => μ)) =
      ∫ b : Fin n → X, ∫ a : Fin m → X, F (Fin.append a b) ∂Measure.pi (fun _ => μ)
        ∂Measure.pi (fun _ => μ) := by
  refine (integral_append μ hF).trans ?_
  have hc := hF.comp (continuous_append (m := m) (n := n))
  exact integral_integral_swap (f := fun a b => F (Fin.append a b))
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))

theorem integral_splice (β : ℝ) {F : Path N L (extent m n) → ℝ}
    (hF : Continuous F) :
    (∫ w, F w ∂base N L β (extent m n)) = ∫ s, ∫ t,
      ∫ z : Fin n → Layer N L, F (splice s t z) ∂Measure.pi (fun _ => law N L β)
        ∂base N L β m ∂base N L β m := by
  let μ := law N L β
  refine (integral_append (m := m+1) (n := n+(m+1)) μ hF).trans ?_
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  let G (z : Fin (n+(m+1)) → Layer N L) := F (Fin.append (n := n+(m+1)) s z)
  have hG : Continuous G :=
    hF.comp (continuous_append.comp (Continuous.prodMk_right s))
  refine (integral_append_swap (m := n) (n := m+1) μ hG).trans ?_
  exact integral_rev μ (fun t : Path N L m => ∫ z : Fin n → Layer N L,
    G (Fin.append z t) ∂Measure.pi (fun _ => μ))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Slab
end
