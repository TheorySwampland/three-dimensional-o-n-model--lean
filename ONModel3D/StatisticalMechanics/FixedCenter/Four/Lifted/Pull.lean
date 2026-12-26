module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Lifted.Ratio

/-! Pull an integrable path test back to the radial history and its
independent uniform frame, retaining its real density as a scalar. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Lifted

open Finset MeasureTheory PhaseDiagram Four.Stream
open scoped ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} {s Δ B : ℝ}

variable [Fintype V] [Fintype E] (G : Graph N V E)
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def pull (Δ : ℝ) (F : Path N V E m → Y) (x : History N V E m × (Frame V E m → Circle)) :=
  G.pathDensity Δ (G.film x.1 x.2) • F (G.film x.1 x.2)

variable {F : Path N V E m → Y}

theorem integrable_pull (hΔ : 0 < Δ)
    (hF : AEStronglyMeasurable F ((Stream.reference N V E).prod volume)) :
    Integrable (fun ω => F (G.path Δ ω)) (G.law m Δ) ↔
      Integrable (pull G Δ F) ((frames N V E m).prod (XY.product (Frame V E m))) := by
  rw [Convert.integrable_path G hΔ hF]
  exact ((Projection.film_preserving G m).integrable_comp
    ((Convert.continuous_pathDensity G m Δ).aestronglyMeasurable.smul hF)).symm

theorem integral_pull (hΔ : 0 < Δ)
    (hF : AEStronglyMeasurable F ((Stream.reference N V E).prod volume))
    (hi : Integrable (fun ω => F (G.path Δ ω)) (G.law m Δ)) :
    (∫ ω, F (G.path Δ ω) ∂G.law m Δ) =
      ∫ r, ∫ θ, pull G Δ F (r,θ) ∂XY.product (Frame V E m) ∂frames N V E m := by
  rw [← integral_prod _ ((integrable_pull G hΔ hF).mp hi), Convert.integral_path G hΔ hF]
  have hp := Projection.film_preserving G m
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable
    (by rw [hp.map_eq]; exact (Convert.continuous_pathDensity G m Δ).aestronglyMeasurable.smul hF)]
  rfl

theorem integrable_density (m : ℕ) (hΔ : 0 < Δ) :
    Integrable (fun x : History N V E m × (Frame V E m → Circle) =>
      G.pathDensity Δ (G.film x.1 x.2)) ((frames N V E m).prod (XY.product (Frame V E m))) := by
  have h := (integrable_pull G hΔ (F := fun _ : Path N V E m => (1:ℝ))
    aestronglyMeasurable_const).mp (integrable_const _)
  unfold pull at h
  simpa only [smul_eq_mul, mul_one] using h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Lifted
end
