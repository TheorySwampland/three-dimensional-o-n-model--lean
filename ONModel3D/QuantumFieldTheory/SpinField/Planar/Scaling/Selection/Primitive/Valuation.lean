module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Valuation.Extension

/-! Recover an analytic drift and a potential from stationary pairings and
transverse equations. The hypotheses refer only to the formal force and
the availability of convergent equations for its transverse zero sets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

open IsLocalRing MvPowerSeries Module UniqueCFT.Rigidity UniqueCFT.Rigidity.Arc
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : ι → MvPowerSeries ι ℝ}

theorem real_generators_of_transverse
    (he : ∀ n, Valuation.Transverse (fun i => complexSeries ι (F i)) n) :
    ∃ r : ℕ, ∃ h : Fin r → (ι → ℝ) → ℝ, (∀ k, AnalyticAt ℝ (h k) 0) ∧
      ∀ x, x ∈ Ideal.span (Set.range fun k => scalar (h k)) ↔
        Dependent (fun i => complexSeries ι (F i)) x :=
  real_generators_of_extension (Valuation.force_extension he)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (b : Basis ι ℝ E) {B : E →L[ℝ] E →L[ℝ] ℝ} {hz : ∀ i, constantCoeff (F i) = 0}

theorem StationaryPairing.potential_of_transverse
    (ht : StationaryPairing F hz (fun i j => B (b j) (b i)))
    (hp : ∀ u : E, u ≠ 0 → 0 < B u u)
    (hd : ∀ i j, constantCoeff (pderiv j (F i)) = 0)
    (he : ∀ n, Valuation.Transverse (fun i => complexSeries ι (F i)) n) :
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
  obtain ⟨r,h,hh,hgen⟩ := real_generators_of_transverse he
  exact ⟨r,h,hh,hgen,ht.potential b hp hd hh hgen⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection
end
