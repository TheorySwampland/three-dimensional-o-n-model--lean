module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Law.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Laplace.Limit

/-! # Polarization at the scalar law fixed by weak convergence -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Law

open Critical Filter MeasureTheory QFTInfra.Foundation StatisticalMechanics
open scoped Topology

open OrderedPhase Laplace
open scoped BoundedContinuousFunction ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {s q : ℕ → ℕ}
    {μ : FieldLaw 1} {C : ℝ} {f : SpinTest 1}

private theorem polarization {X : Type} [MeasurableSpace X] {ρ : Measure X}
    {u v w : X → ℝ} (hs : ∀ x, w x = u x + v x)
    (hu : Integrable (fun x => u x ^ 2) ρ) (hv : Integrable (fun x => v x ^ 2) ρ)
    (hw : Integrable (fun x => w x ^ 2) ρ) :
    (∫ x, u x * v x ∂ρ) =
      ((∫ x, w x ^ 2 ∂ρ) - (∫ x, u x ^ 2 ∂ρ) - (∫ x, v x ^ 2 ∂ρ)) / 2 := by
  rw [← integral_sub hw hu, ← integral_sub (show Integrable
    (fun x => w x ^ 2 - u x ^ 2) ρ from hw.sub hu) hv, ← integral_div]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp only [hs]; ring)

private theorem additive (f g : RealTest) :
    componentTest (N := 1) 0 (f + g) = componentTest 0 f + componentTest 0 g := by
  let L : RealTest →L[ℝ] SpinTest 1 := SchwartzMap.postcompCLM
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 0 (1 : ℝ)))
  exact map_add L f g

theorem Row.pair (r : Row ν s q μ C) (f g : RealTest)
    (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g) :
    Tendsto (fun n => ∫ σ, reading ν (s n) (q n) f σ * reading ν (s n) (q n) g σ ∂ν.toMeasure)
      atTop (𝓝 (∫ ω, ω (componentTest 0 f) * ω (componentTest 0 g) ∂μ.toMeasure)) := by
  have ht (u : RealTest) (hu : HasCompactSupport ⇑u) :=
    reading_sq_limit r.control r.width r.grows hu (weak r.control r.width r.converges u)
  have hs : HasCompactSupport ⇑(f + g) := hf.add hg
  have hi (u : RealTest) :
      Integrable (fun ω => (ω (componentTest 0 u))^2) μ.toMeasure :=
    (r.even _ (k := 1) le_rfl).1
  rw [polarization (w := fun ω => ω (componentTest 0 (f+g)))
    (fun ω => by rw [additive, map_add]) (hi f) (hi g) (hi (f+g))]
  apply (((ht _ hs).sub (ht f hf)).sub (ht g hg) |>.div_const 2).congr
  intro n
  have hi' (u : RealTest) :=
    ((Laplace.reading_bounded r.control r.width q u n).pow 2).integrable ν.toMeasure
  exact (polarization (u := reading ν (s n) (q n) f)
    (v := reading ν (s n) (q n) g) (w := reading ν (s n) (q n) (f+g))
    (fun σ => by rw [← grid_component, ← grid_component, ← grid_component, additive, map_add])
    (hi' f) (hi' g) (hi' (f+g))).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Law
end
