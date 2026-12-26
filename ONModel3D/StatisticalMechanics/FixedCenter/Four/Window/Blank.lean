module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Window.Array

/-! The physical observation law relative to independent free paths
and centers. The endpoint likelihood is the product of the ordinary
drift densities over all branches. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Window

open MeasureTheory Finset Four.Stream LeeYang Moderate
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ComplexConjugate ENNReal

variable {N : ℕ+} {V E : Type} {m : ℕ} {β s Δ a B : ℝ}

variable (G : Graph N V E) [Fintype E]

def endpoint (s : ℝ) (z : Path N V E m) :=
  ∏ i, Polar.tilt s (G.drift z.1 i) (Polar.last (z.2 i))

theorem endpoint_pos (s : ℝ) (z : Path N V E m) : 0 < endpoint G s z :=
  prod_pos fun _ _ => Polar.tilt_pos _ _ _

theorem continuous_endpoint (m : ℕ) (s : ℝ) :
    Continuous (endpoint (m := m) G s) := by
  refine continuous_finsetProd (f := fun i (z : Path N V E m) =>
    Polar.tilt s (G.drift z.1 i) (Polar.last (z.2 i))) univ ?_
  intro i _
  have hc : Continuous (fun z : Path N V E m => (G.drift z.1 i, Polar.last (z.2 i))) :=
    ((continuous_apply i).comp (G.continuous_drift.comp continuous_fst)).prodMk
      (Polar.continuous_last.comp ((continuous_apply i).comp continuous_snd))
  exact (Polar.continuous_tilt s).comp hc

theorem branch_preserving (m : ℕ) (hΔ : 0 < Δ) (r : Base N V E) :
    MeasurePreserving (fun W : Mesh.Sample m (Index E) => (G.path Δ (r,W)).2)
      (Mesh.law m (Index E) Δ)
      ((paths E m Δ).withDensity fun Z => ENNReal.ofReal (endpoint G (m * Δ) (r,Z))) := by
  have hm (i : Branch E) : Measurable (fun Z : Fin m → ℂ =>
      Polar.tilt (m * Δ) (G.drift r i) (Polar.last Z)) :=
    ((Polar.continuous_tilt _).comp (continuous_const.prodMk Polar.continuous_last)).measurable
  have he (i : Branch E) := Polar.law_drift m hΔ (G.drift r i)
  rw [paths, show (fun Z => ENNReal.ofReal (endpoint G (m * Δ) (r,Z))) =
    (fun Z => ENNReal.ofReal (∏ i, Polar.tilt (m * Δ) (G.drift r i) (Polar.last (Z i)))) by rfl,
    ← pi_density hm (fun i z => (Polar.tilt_pos _ _ _).le) he]
  exact Convert.branch_preserving G m Δ r

variable [Fintype V]

def density (s : ℝ) (z : Path N V E m) := Fill.density G z.1 * endpoint G s z

theorem density_pos (s : ℝ) (z : Path N V E m) : 0 < density G s z :=
  mul_pos (Fill.density_pos G _) (endpoint_pos G _ _)

theorem continuous_density (m : ℕ) (s : ℝ) : Continuous (density (m := m) G s) :=
  ((Fill.continuous_density G).comp continuous_fst).mul (continuous_endpoint G m s)

theorem path_preserving (m : ℕ) (hΔ : 0 < Δ) :
    MeasurePreserving (G.path Δ) (G.law m Δ)
      ((blank G m Δ).withDensity fun z => ENNReal.ofReal (density G (m * Δ) z)) := by
  unfold density blank
  rw [← prod_density (Fill.continuous_density G).measurable
    (fun p => (Fill.density_pos G p).le) (Fill.pool_eq G) (continuous_endpoint G m _).measurable]
  exact conditional (f := fun r W => (G.path (m := m) Δ (r,W)).2)
    (Convert.continuous_path G m Δ).snd.measurable
    (continuous_endpoint G m _).measurable (branch_preserving G m hΔ)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Window
end
