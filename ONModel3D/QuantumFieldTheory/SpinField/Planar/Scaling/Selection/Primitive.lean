module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Analytic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Arc
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Marker

/-! Construct one analytic replacement and one potential from finite
stationary pairings and generators of the integral closure. All estimates
are on the original drift space, including its zero set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

open IsLocalRing MvPowerSeries Module UniqueCFT.Rigidity UniqueCFT.Rigidity.Arc
open scoped Topology

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (b : Basis ι ℝ E) {B : E →L[ℝ] E →L[ℝ] ℝ}
    {F : ι → MvPowerSeries ι ℝ} {hz : ∀ i, constantCoeff (F i) = 0}
    {h : κ → (ι → ℝ) → ℝ}

/-- The original force is formal. Its analytic replacement agrees to
first relative order and uses the given positive pairing throughout
the chart. The power bound and the increment bound concern the same
potential, chosen before the sequence of steps. -/
theorem StationaryPairing.potential
    (ht : StationaryPairing F hz (fun i j => B (b j) (b i)))
    (hp : ∀ u : E, u ≠ 0 → 0 < B u u)
    (hd : ∀ i j, constantCoeff (pderiv j (F i)) = 0)
    (hh : ∀ k, AnalyticAt ℝ (h k) 0)
    (hgen : ∀ x, x ∈ Ideal.span (Set.range fun k => scalar (h k)) ↔
      Dependent (fun i => complexSeries ι (F i)) x) :
    ∃ f : E → E, AnalyticAt ℝ f 0 ∧ Relative (fun _ => B) f ∧
      (∀ i, complexSeries ι (F i) - scalar (residual b f i) ∈
        maximalIdeal (MvPowerSeries ι ℂ) * Ideal.span (Set.range fun k => scalar (h k))) ∧
      (∃ V : ι → κ → MvPowerSeries ι ℂ, (∀ i k, Approx.Conv (V i k)) ∧
        ∀ i, scalar (residual b f i) = ∑ k, V i k * scalar (h k)) ∧
      (∃ K > (0:ℝ), ∀ᶠ x in 𝓝 (0:E),
        ‖fun k => h k (b.equivFunL x)‖ ≤ K * ‖f x‖ ∧
        ‖f x‖ ≤ K * ‖fun k => h k (b.equivFunL x)‖) ∧
      ∃ (U : E → ℝ) (a L D δ : ℝ), 0 < a ∧ 0 < L ∧ 0 ≤ D ∧ 0 < δ ∧ δ ≤ 1 ∧
        (∀ᶠ x in 𝓝 (0:E), |U x| ≤ D * ‖f x‖ ^ (1+δ)) ∧
        (∀ᶠ z : E × E in 𝓝 (0,0),
          a * ‖f z.1‖ ^ 2 - L * ‖z.2-z.1-f z.1‖ ^ 2 ≤ U z.2 - U z.1) := by
  have hreal (i : ι) (d : ι →₀ ℕ) : (coeff d (complexSeries ι (F i))).im = 0 := by
    change (coeff d (MvPowerSeries.map (algebraMap ℝ ℂ) (F i))).im = 0
    rw [coeff_map]
    exact Complex.ofReal_im _
  have hzero (i : ι) : constantCoeff (complexSeries ι (F i)) = 0 := by
    rw [complexSeries_constant,hz,Complex.ofReal_zero]
  have hflat (i j : ι) : constantCoeff (pderiv j (complexSeries ι (F i))) = 0 := by
    rw [complexSeries_pderiv,complexSeries_constant,hd,Complex.ofReal_zero]
  have hint (k : κ) := (hgen _).mp (Ideal.subset_span (Set.mem_range_self k))
  obtain ⟨f,hf,hr,he,hv,hb⟩ := ht.formal.exists_replacement b hp hreal hzero hflat hh
    hint (fun x => (hgen x).mpr)
  exact ⟨f,hf,hr,he,hv,hb,potential_of_analytic hr hf⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection
end
