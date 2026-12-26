module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Convert.Continuity

/-! Conditional product densities in complex coordinates, first fixing
the spins and centers and then adjoining their common density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Convert

open Finset MeasureTheory Four.Stream
open scoped ENNReal

variable {N : ℕ+} {V E : Type} {m : ℕ} {s Δ : ℝ}

variable [Fintype E] (G : Graph N V E)

theorem conditional_scene (hs : 0 < s) (q : Base N V E) :
    MeasurePreserving (G.Z q s) (Mesh.step (Index E) s)
      (volume.withDensity fun y => ENNReal.ofReal
        (∏ i, Normal.pdf s (1 + (s:ℂ) * G.drift q i) (y i))) := by
  have he (i : Branch E) := Normal.gauss_eq hs (1 + (s:ℂ) * G.drift q i)
  rw [volume_pi, ← pi_density (fun i =>
    (Normal.continuous_pdf_right s (1 + (s:ℂ) * G.drift q i)).measurable)
    (fun i z => (Normal.pdf_pos hs _ z).le) he]
  exact Z_preserving G s q

theorem conditional_path (m : ℕ) (hΔ : 0 < Δ) (q : Base N V E) :
    MeasurePreserving (fun W : Mesh.Sample m (Index E) => (G.path Δ (q,W)).2)
      (Mesh.law m (Index E) Δ) (volume.withDensity fun z => ENNReal.ofReal
        (∏ i, Polar.density Δ (G.drift q i) (z i))) := by
  have he (i : Branch E) := Polar.law_eq m hΔ (G.drift q i)
  rw [volume_pi, ← pi_density (fun i =>
    (Polar.continuous_density (m := m) Δ (G.drift q i)).measurable)
    (fun i z => (Polar.density_pos hΔ _ z).le) he]
  exact branch_preserving G m Δ q

variable [Fintype V]

theorem lift {U X : Type} [MeasurableSpace U] [MeasurableSpace X]
    {ν : Measure U} {ρ : Measure X} [SFinite ν] [SFinite ρ]
    {f : Base N V E → U → X} {u : Base N V E × X → ℝ}
    (hf : Measurable (Function.uncurry f)) (hu : Measurable u)
    (hp : ∀ q, MeasurePreserving (f q) ν (ρ.withDensity fun x => ENNReal.ofReal (u (q,x)))) :
    MeasurePreserving (fun p : Base N V E × U => (p.1, f p.1 p.2)) (G.pool.prod ν)
      (((Stream.reference N V E).prod ρ).withDensity fun z =>
        ENNReal.ofReal (G.density z.1 * u z)) := by
  rw [← prod_density G.continuous_density.measurable (fun q => (G.density_pos q).le) G.pool_eq hu]
  exact conditional hf hu hp

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Convert
end
