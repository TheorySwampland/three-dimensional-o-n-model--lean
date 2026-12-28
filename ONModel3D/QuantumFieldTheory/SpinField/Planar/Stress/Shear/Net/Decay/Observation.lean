module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.ChangeBound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Root.Tail

/-! Integrating out the Gaussian noise contracts the error of a retained
tuple and the absolute size of a discarded one. The two tables use the
same underlying spin configuration. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Gain

open MeasureTheory StatisticalMechanics.PhaseDiagram
open Fixed.Construction Fixed.Construction.Mesh Posterior Root.Trim

variable {I J : Type} [Fintype I] [Fintype J] {T : Grid.Table I} {U : Grid.Table J}
    {ν : Grid.Law} {n : ℕ}

theorem meanMixed_le_absolute (hT : IntegrableTable ν T)
    (i : Fin n → I) (b : Fin n → Axis) :
    (∫ σ, |meanMixed ν T.signal T.velocity n i b (fun u => T.signal u σ)| ∂ν.toMeasure)
      ≤ absolute T ν i b := by
  have hf := hT n i b
  unfold absolute
  rw [integral_prod _ hf.abs]
  exact integral_mono hf.integral_prod_left.abs hf.abs.integral_prod_left
    (fun _ => abs_integral_le_integral_abs)

theorem meanMixed_le_drift (e : J ↪ I) (hT : IntegrableTable ν T) (hU : IntegrableTable ν U)
    (i : Fin n → J) (b : Fin n → Axis) :
    (∫ σ, |meanMixed ν T.signal T.velocity n (e ∘ i) b (fun u => T.signal u σ) -
      meanMixed ν U.signal U.velocity n i b (fun u => U.signal u σ)| ∂ν.toMeasure)
      ≤ drift T U e ν i b := by
  let f := derivative T ν n (e ∘ i) b
  let g := derivative U ν n i b
  have hf : Integrable f (ν.toMeasure.prod (Grid.noise I)) := hT n (e ∘ i) b
  have hg : Integrable g (ν.toMeasure.prod (Grid.noise J)) := hU n i b
  have hk := (preserving_restrict ν e).integrable_comp_of_integrable hg
  have hd := (hf.sub hk).abs
  change _ ≤ ∫ x, |(f - g ∘ restrict e) x| ∂ν.toMeasure.prod (Grid.noise I)
  rw [integral_prod _ hd]
  refine integral_mono_ae (hf.integral_prod_left.sub hg.integral_prod_left).abs
    hd.integral_prod_left ?_
  filter_upwards [hf.prod_right_ae,hg.prod_right_ae] with σ hs hu
  have hp := preserving_noise e
  have hm := integral_map hp.aemeasurable (f := fun ξ => g (σ,ξ))
    (by rw [hp.map_eq]; exact hu.aestronglyMeasurable)
  rw [hp.map_eq] at hm
  change |(∫ ξ, f (σ,ξ) ∂Grid.noise I) - ∫ ξ, g (σ,ξ) ∂Grid.noise J| ≤ _
  erw [hm, ← integral_sub hs (hp.integrable_comp_of_integrable hu)]
  exact abs_integral_le_integral_abs

variable {Ω : Type} [MeasurableSpace Ω] {π : Measure Ω} {X Y : Ω → ℝ} {E : ℝ}

theorem integral_of_charge (h : Charge π (fun _ => True) X E)
    (hY : ∀ ω, 0 ≤ Y ω) (hle : ∀ ω, Y ω ≤ X ω) :
    (∫ ω, Y ω ∂π) ≤ E := by
  obtain ⟨g,hi,hg,hx⟩ := h
  exact (integral_mono_of_nonneg (.of_forall hY) hi
    (.of_forall fun ω => (hle ω).trans ((hx ω).2 trivial))).trans hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Gain
end
