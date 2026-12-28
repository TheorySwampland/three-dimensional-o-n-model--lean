module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Marginal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Density

/-! Retain the local bond experiments in the protected regions. Their
joint success prediction is all that needs to agree between the two
kernels. The experiments in the middle annulus may be different. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete

open MeasureTheory ProbabilityTheory
open NonGaussian (betaChi)
open Ring.Lattice (state)
open scoped ENNReal

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
  {spin : Ω → SpinConfiguration 2} {P Q : Measure Ω} {E : Set Ω}
  {κ η : Kernel (SpinConfiguration 2) Ω}
  {K R : ℕ} {b D : ℝ}

private theorem restricted {μ : Measure (SpinConfiguration 2)}
    (hs : Measurable spin) (hp : P = μ.bind κ)
    (hr : ∀ σ, ∀ᵐ ω ∂κ σ, spin ω = σ)
    (hE : MeasurableSet E) {f : SpinConfiguration 2 → Y} (hf : Measurable f)
    {A : Set Y} (hA : MeasurableSet A) :
    ((P.restrict E).map (f ∘ spin)) A =
      ∫⁻ σ, (f ⁻¹' A).indicator (fun _ => 1) σ * κ σ E ∂μ := by
  have hm : Measurable ((f ⁻¹' A).indicator (fun _ => (1 : ℝ≥0∞))) :=
    measurable_const.indicator (hf hA)
  rw [← Wall.kernel_weight hs hp hr hm hE, withDensity_apply _ hE,
    Measure.map_apply (hf.comp hs) hA, ← lintegral_indicator_one ((hf.comp hs) hA)]
  exact lintegral_congr fun _ => rfl

/-- Restrict to the local event first and then read an arbitrary
measurable function of the two protected ends. The measures here are
unnormalized, so the event need not have positive probability. -/
theorem Dominates.experiment (h : Dominates K R b D)
    (hs : Measurable spin) (hp : P = (state K R betaChi).toMeasure.bind κ)
    (hq : Q = (state K R b).toMeasure.bind η)
    (hr : ∀ σ, ∀ᵐ ω ∂κ σ, spin ω = σ) (hr' : ∀ σ, ∀ᵐ ω ∂η σ, spin ω = σ)
    (hE : MeasurableSet E) (he : ∀ σ, κ σ E = η σ E)
    (hdep : DependsOn (fun σ => κ σ E) (ends K R))
    {f : SpinConfiguration 2 → Y} (hf : Measurable f) (hd : DependsOn f (ends K R)) :
    (P.restrict E).map (f ∘ spin) ≤ ENNReal.ofReal D • (Q.restrict E).map (f ∘ spin) := by
  refine Measure.le_iff.mpr fun A hA => ?_
  rw [smul_apply, smul_eq_mul, restricted hs hp hr hE hf hA, restricted hs hq hr' hE hf hA]
  simp_rw [← he]
  refine h _ ((measurable_const.indicator (hf hA)).mul (κ.measurable_coe hE)) ?_
  intro σ τ hx
  exact congrArg₂ (· * ·) (congrArg (A.indicator (1 : Y → ℝ≥0∞)) (hd hx)) (hdep hx)

/-- The density input to `Cut.of_record`. The wall readings need only
be measurable and supported at the protected ends. -/
def Dominates.record (h : Dominates K R b D)
    (hs : Measurable spin) (hp : P = (state K R betaChi).toMeasure.bind κ)
    (hq : Q = (state K R b).toMeasure.bind η)
    (hr : ∀ σ, ∀ᵐ ω ∂κ σ, spin ω = σ) (hr' : ∀ σ, ∀ᵐ ω ∂η σ, spin ω = σ)
    (a : Trial Ω) (hm : ∀ e, Measurable (a.wall e))
    (hd : ∀ e, DependsOn (a.wall e) (ends K R))
    (hg : MeasurableSet a.good) (he : ∀ σ, κ σ a.good = η σ a.good)
    (hdep : DependsOn (fun σ => κ σ a.good) (ends K R)) :
    Record ℝ≥0∞ P Q a.good
      (fun ω => ENNReal.ofReal (a.wall false (spin ω) * a.wall true (spin ω))) D := by
  let w (σ : SpinConfiguration 2) := ENNReal.ofReal (a.wall false σ * a.wall true σ)
  have hw : Measurable w := ((hm false).mul (hm true)).ennreal_ofReal
  have hloc : DependsOn w (ends K R) := by
    intro σ τ hx
    simp only [w, hd false hx, hd true hx]
  exact Record.observed (w ∘ spin) (hw.comp hs) id measurable_id rfl
    (h.experiment hs hp hq hr hr' hg he hdep hw hloc)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete
end
