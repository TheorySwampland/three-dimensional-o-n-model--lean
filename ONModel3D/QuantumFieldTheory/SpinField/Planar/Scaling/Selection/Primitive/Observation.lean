module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Algebra
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Reading

/-! Local potential and analytic force from finite stationary data.
The only analytic estimates on the observation system are on iterated
directional derivatives at the initial point. The formal force itself
is never assumed to converge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

open IsLocalRing MvPowerSeries Module UniqueCFT.Rigidity
open UniqueCFT.Rigidity.Arc (complexSeries complexSeries_constant Dependent scalar residual)
open scoped Topology

variable {ι α : Type} [Fintype ι] [DecidableEq ι] {F : ι → MvPowerSeries ι ℝ}
    {T : Terminal.Observation ι α}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (b : Basis ι ℝ E) {B : E →L[ℝ] E →L[ℝ] ℝ} {hz : ∀ i, constantCoeff (F i) = 0}

theorem StationaryPairing.potential_of_observation
    (ht : StationaryPairing F hz (fun i j => B (b j) (b i)))
    (hp : ∀ u : E, u ≠ 0 → 0 < B u u)
    (hd : ∀ i j, constantCoeff (pderiv j (F i)) = 0)
    (hg : Branch.Growth T)
    (hm : Terminal.MarkerAlong (fun i => complexSeries ι (F i)) T.response)
    (hj : QuotientReading F T) :
    ∃ r : ℕ, ∃ h : Fin r → (ι → ℝ) → ℝ, (∀ k, AnalyticAt ℝ (h k) 0) ∧
      (∀ x, x ∈ Ideal.span (Set.range fun k => scalar (h k)) ↔
        Dependent (fun i => complexSeries ι (F i)) x) ∧
      ∃ f : E → E, AnalyticAt ℝ f 0 ∧ Relative (fun _ => B) f ∧
      (∀ i, complexSeries ι (F i) - scalar (residual b f i) ∈
        maximalIdeal (MvPowerSeries ι ℂ) * Ideal.span (Set.range fun k => scalar (h k))) ∧
      (∃ V : ι → Fin r → MvPowerSeries ι ℂ, (∀ i k, Approx.Conv (V i k)) ∧
        ∀ i, scalar (residual b f i) = ∑ k, V i k * scalar (h k)) ∧
      (∃ K > (0:ℝ), ∀ᶠ x in 𝓝 (0:E),
        ‖fun k => h k (b.equivFunL x)‖ ≤ K * ‖f x‖ ∧
        ‖f x‖ ≤ K * ‖fun k => h k (b.equivFunL x)‖) ∧
      ∃ (U : E → ℝ) (a L D δ : ℝ), 0 < a ∧ 0 < L ∧ 0 ≤ D ∧ 0 < δ ∧ δ ≤ 1 ∧
        (∀ᶠ x in 𝓝 (0:E), |U x| ≤ D * ‖f x‖ ^ (1+δ)) ∧
        (∀ᶠ z : E × E in 𝓝 (0,0),
          a * ‖f z.1‖ ^ 2 - L * ‖z.2-z.1-f z.1‖ ^ 2 ≤ U z.2 - U z.1) := by
  have hf (i) : constantCoeff (complexSeries ι (F i)) = 0 := by
    rw [complexSeries_constant,hz,Complex.ofReal_zero]
  exact ht.potential_of_transverse b hp hd (ObservationRing.probe
    (ObservationRing.centered_growth hg) (ObservationRing.centered_marker hm) hf (fun _ => rfl)
    (ObservationRing.centered_jets hj.jets)).transverse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection
end
