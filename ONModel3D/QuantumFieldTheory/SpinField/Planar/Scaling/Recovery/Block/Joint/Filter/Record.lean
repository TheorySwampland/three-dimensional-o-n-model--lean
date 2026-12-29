module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Joint.Filter.Product
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Convergence of products of regional conditional means

A common increasing record length suffices. The variables may
also use auxiliary randomness in the coupling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Joint

open Critical Filter MeasureTheory QFTInfra.Foundation
open Strong.Magnetic (info info_le)
open scoped Topology

variable {I : Type} [Fintype I] {Ξ : Type*} [m : MeasurableSpace Ξ]
    {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {G : Ξ → Field 2} {μ : FieldLaw 2} {D : I → Set (Point 2)} {b : I → ℕ → Cut}
    {Y : I → Ξ → ℝ}

theorem conditional_mem {Z : Ξ → ℝ} (hz : Measurable Z)
    (hZ : ∀ ξ, Z ξ ∈ Set.Icc (0:ℝ) 1) {A : MeasurableSpace Ξ} (ha : A ≤ m) :
    ∀ᵐ ξ ∂ρ, (ρ[Z | A]) ξ ∈ Set.Icc (0:ℝ) 1 := by
  have hi : Integrable Z ρ := Integrable.of_bound hz.aestronglyMeasurable 1
    (.of_forall fun ξ => (Real.norm_of_nonneg (hZ ξ).1).trans_le (hZ ξ).2)
  have hp := condExp_nonneg (m := A) (μ := ρ) (f := Z) (.of_forall fun ξ => (hZ ξ).1)
  have hq := condExp_mono (m := A) hi (integrable_const (1:ℝ))
    (.of_forall fun ξ => (hZ ξ).2)
  rw [condExp_const ha] at hq
  filter_upwards [hp,hq] with ξ hx hy using ⟨hx,hy⟩

theorem absolute {X : ℕ → Ξ → ℝ} {Z : Ξ → ℝ}
    (hx : ∀ j, Integrable (X j) ρ) (hz : Integrable Z ρ)
    (hX : ∀ j, ∀ᵐ ξ ∂ρ, X j ξ ∈ Set.Icc (0:ℝ) 1)
    (hZ : ∀ᵐ ξ ∂ρ, Z ξ ∈ Set.Icc (0:ℝ) 1)
    (ht : ∀ᵐ ξ ∂ρ, Tendsto (fun j => X j ξ) atTop (𝓝 (Z ξ))) :
    Tendsto (fun j => ∫ ξ, |X j ξ - Z ξ| ∂ρ) atTop (𝓝 0) := by
  rw [← integral_zero (μ := ρ) (G := ℝ)]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun j => ((hx j).sub hz).abs.aestronglyMeasurable) (integrable_const _) (fun j => ?_) ?_
  · filter_upwards [hX j,hZ] with ξ h₁ h₂
    rw [Real.norm_eq_abs,abs_abs]
    exact abs_sub_le_iff.mpr
      ⟨(sub_le_self _ h₂.1).trans h₁.2,(sub_le_self _ h₁.1).trans h₂.2⟩
  filter_upwards [ht] with ξ hξ
  simpa only [sub_self,abs_zero] using (hξ.sub_const (Z ξ)).abs

theorem records (hp : Measurable G) (hg : ρ.map G = μ.toMeasure)
    (hb : ∀ i, Generates (D i) μ (b i))
    (hy : ∀ i, Measurable (Y i)) (hY : ∀ i ξ, Y i ξ ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun j => ∫ ξ,
      |(∏ i, (ρ[Y i | MeasurableSpace.comap (Cell.read (b i) j ∘ G) inferInstance]) ξ) -
        ∏ i, (ρ[Y i | MeasurableSpace.comap G (info (D i))]) ξ| ∂ρ) atTop (𝓝 0) := by
  have hu (i j) := ((Cell.measurable_read (b i) j).comp hp).comap_le
  have hd (i) := (MeasurableSpace.comap_mono (g := G) (info_le (D i))).trans hp.comap_le
  have hv (i j) := conditional_mem (ρ := ρ) (hy i) (hY i) (hu i j)
  have hw (i) := conditional_mem (ρ := ρ) (hy i) (hY i) (hd i)
  exact product (fun _ _ => integrable_condExp) (fun _ => integrable_condExp)
    hv hw fun i => absolute (fun _ => integrable_condExp) integrable_condExp
      (hv i) (hw i) (converge hp hg (hb i) (hy i) (hY i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Joint
end
