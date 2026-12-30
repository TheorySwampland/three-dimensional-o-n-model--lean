module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Entry.Passage.Vector

/-! Continuous path readings with common moment controls converge in mean square on any coupling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Entry.Passage

open Critical Filter MeasureTheory
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Response.Root (Weight)
open Stress.Shear.Net.Law.Limit
open scoped OnePoint Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsFiniteMeasure ρ]
    {D : Type} [Fintype D]
    {X : ℕ → Ξ → D → ℝ} {Y : Ξ → D → ℝ}

open Equator.Rigid.Special.Axis.Margin (integral_sq_sub_tendsto)

theorem square_limit {P : Stage → ProbabilityMeasure (D → ℝ)} {c B : ℝ}
    (hp : Stress.Shear.Net.Law.Limit.Path P c B) {F : Stage → (D → ℝ) → ℝ} (hf : Tame P F)
    (hX : ∀ n, Measurable (X n))
    (hm : ∀ᶠ n : ℕ in atTop, MeasurePreserving (X n) ρ (P n).toMeasure)
    (hy : MeasurePreserving Y ρ (P ∞).toMeasure)
    (h : ∀ i, TendstoInMeasure ρ (fun n ξ => X n ξ i) atTop (fun ξ => Y ξ i)) :
    Tendsto (fun n : ℕ => ∫ ξ, (F n (X n ξ) - F ∞ (Y ξ))^2 ∂ρ) atTop (𝓝 0) := by
  have hs (a : Stage) : Measurable (F a) :=
    (hf.continuous.comp (continuous_const.prodMk continuous_id)).measurable
  have hu (a : Stage) : MemLp (F a) 2 (P a).toMeasure := by
    refine (memLp_two_iff_integrable_sq (hs a).aestronglyMeasurable).mpr ?_
    simpa only [sq] using (hf.mul hf).integrable a
  have hpass (a : Stage) {Z : Ξ → D → ℝ} (hz : MeasurePreserving Z ρ (P a).toMeasure) :
      (∫ ξ, F a (Z ξ)^2 ∂ρ) = ∫ x, F a x^2 ∂(P a).toMeasure := by
    rw [← hz.map_eq,integral_map hz.measurable.aemeasurable ((hs a).pow_const 2).aestronglyMeasurable]
  have ht : Tendsto (fun n : ℕ => ∫ ξ, F n (X n ξ)^2 ∂ρ) atTop (𝓝 (∫ ξ, F ∞ (Y ξ)^2 ∂ρ)) := by
    rw [hpass _ hy]
    simp only [sq]
    refine (hp.tendsto_integral (hf.mul hf)).congr' ?_
    filter_upwards [hm] with n hn
    simpa only [sq] using (hpass _ hn).symm
  obtain ⟨N,hN⟩ := eventually_atTop.mp hm
  have hv := vector_limit hf.continuous hX h
  rw [← tendsto_add_atTop_iff_nat N]
  exact integral_sq_sub_tendsto
    (fun n => (hu _).comp_measurePreserving (hN (n+N) (by omega)))
    ((hu _).comp_measurePreserving hy) (hv.comp (tendsto_add_atTop_nat N))
    ((tendsto_add_atTop_iff_nat N).mpr ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Entry.Passage
end
