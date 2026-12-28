module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Error
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Affine

/-! Exchange the local readings for two common tables, before and after
insertion. Each common table contributes its chain error twice.
The posterior comparison is used only for the first position terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable {ν : Grid.Law} {r : ℕ} {M E F R L : ℝ} {c : Part} {X : Observable}

theorem exchange_error {A B P Q : Observable}
    (hX : Integrable X ν.toMeasure)
    (hA : Integrable A ν.toMeasure) (hB : Integrable B ν.toMeasure)
    (hP : Integrable P ν.toMeasure) (hQ : Integrable Q ν.toMeasure)
    (hr : (∫ σ, |X σ - (A σ - B σ)| ∂ν.toMeasure) ≤ R)
    (he : (∫ σ, |A σ - P σ| ∂ν.toMeasure) ≤ E)
    (hf : (∫ σ, |B σ - Q σ| ∂ν.toMeasure) ≤ F) :
    (∫ σ, |X σ - (P σ - Q σ)| ∂ν.toMeasure) ≤ R + (E + F) := by
  have h₁ : Integrable (fun σ => |X σ - (A σ - B σ)|) ν.toMeasure :=
    (hX.sub (hA.sub hB)).abs
  have h₂ : Integrable (fun σ => |A σ - P σ|) ν.toMeasure := (hA.sub hP).abs
  have h₃ : Integrable (fun σ => |B σ - Q σ|) ν.toMeasure := (hB.sub hQ).abs
  refine (integral_mono (hX.sub (hP.sub hQ)).abs (h₁.add (h₂.add h₃)) ?_).trans ?_
  · intro σ
    change |X σ - (P σ - Q σ)| ≤ |X σ - (A σ - B σ)| + (|A σ - P σ| + |B σ - Q σ|)
    rw [show X σ - (P σ - Q σ) =
      X σ - (A σ - B σ) + ((A σ - P σ) - (B σ - Q σ)) by ring]
    exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_sub _ _))
  rw [integral_add' h₁ (h₂.add h₃), integral_add' h₂ h₃]
  exact add_le_add hr (add_le_add he hf)

variable {I K : Type} [Fintype I] [Fintype K]
    {T : Grid.Table I} {U : Grid.Table K}

theorem exchange (e : Option K ≃ I) (hν : IsFreeBoundaryState betaChi ν)
    (hM : 1 ≤ M) (hz : T.pos (e none) = 0) (hy : ∀ j, U.pos j = T.pos (e (some j)))
    (hS : ∀ u, IsBoundedObservable (T.signal u))
    (hV : ∀ i b j, IsBoundedObservable (T.velocity i b j))
    (hT : ∀ u, IsBoundedObservable (U.signal u))
    (hW : ∀ i b j, IsBoundedObservable (U.velocity i b j))
    (hs : ∀ u, DependsOn (T.signal u) (box r : Set Site))
    (ht : ∀ u, DependsOn (U.signal u) (box r : Set Site))
    (hX : Integrable X ν.toMeasure)
    (hr : (∫ σ, |X σ - (Grid.centered ν (fullRead T ν M c) σ -
      Grid.centered ν (fullRead U ν M c) σ)| ∂ν.toMeasure) ≤ R)
    (he : Residual T ν M c E) (hf : Residual U ν M c F) (hL : 0 < L) :
    wallReading ν X r ≤ R + (2 * E + 2 * F) +
      (L * Table.affineCost U.pos (polarization c)
        (Table.changeDistance ν r e T.signal T.velocity U.signal U.velocity) +
        Table.affineCost U.pos (polarization c) (Table.speedCost ν e T.velocity U.velocity) / L) := by
  have hi : Integrable (Grid.centered ν (fullRead T ν M c)) ν.toMeasure :=
    (fullRead_integrable ν c hM hS hV hs).sub (integrable_const _)
  have hj : Integrable (Grid.centered ν (fullRead U ν M c)) ν.toMeasure :=
    (fullRead_integrable ν c hM hT hW ht).sub (integrable_const _)
  exact Table.change_affine e _ hν hz hy hS hV hT hW hX
    (exchange_error hX hi hj (positionRead_zero ν c hS hV).1 (positionRead_zero ν c hT hW).1 hr
      (he.centered hM hS hV hs) (hf.centered hM hT hW ht)) r hL

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
