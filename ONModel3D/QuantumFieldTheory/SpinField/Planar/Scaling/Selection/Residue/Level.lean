module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Level.Opening
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight

/-! Use the same depth arrays, letter probabilities and actual speed
for finite stationary contact and for the meeting with a positive
stationary law. The zero set tested by actual visits is allowed to be
singular. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue

open Asymptotics Filter Module Reference Meet Meet.Weight
open scoped Topology Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A X H V Ω R J I : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup H] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup R] [NormedSpace ℝ R]
  [Fintype A] [MeasurableSpace A] [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A]
  {c : ℕ} {C : Channel c A} {D : Detector A X} {h : X → H} {U : X → Reader A}
  {G : X → Source} {p : X → Table A} {l : Filter ℕ} {Z : X → V}
  {q : ℕ → Letters A} {w K : ℕ → ℝ} {S : Space Ω V R} {m : ℕ}
  {b : Basis ι ℝ X} {F : ι → MvPowerSeries ι ℂ}
  {raw : ℕ → FormalMultilinearSeries ℝ X V} {f : ℕ → FormalMultilinearSeries ℝ X X}
  {layer : ℕ → ℕ → FormalMultilinearSeries ℝ X V} {u : Reference.Expansion ℕ A X}
  {M : ℕ → ℕ → Depth.Sample ι ℕ V}

/-- The finite and positive stationary tests refer to the same raw
table and the same uncorrected drift. -/
structure Observations (l : Filter ℕ) (b : Basis ι ℝ X) (F : ι → MvPowerSeries ι ℂ)
    (w : ℕ → ℝ) (h : X → H) (Z : X → V) {Λ : Type*} (read : Λ → X) (step : Λ → Λ)
    (raw : ℕ → FormalMultilinearSeries ℝ X V) (f : ℕ → FormalMultilinearSeries ℝ X X) : Prop where
  bounded : BoundedCoeff l raw
  drift : Fixed.Converges l b F f
  finite : Fixed.Stationary l b F Z raw
  positive : StationaryReadings l h Z w read step raw f

theorem Observations.of_levels [l.NeBot] [l.IsCountablyGenerated] [CompleteSpace V]
    (P : Family C D h U G p) (hm : 2 ≤ m)
    (hw : Tendsto w l (𝓝 0)) (hp : ∀ᶠ s in l, 0 < w s)
    (hq : Tendsto (fun s => D.read (q s)) l (𝓝 (D.read (P.letter 0))))
    (hK : ∀ᶠ s in l, 0 ≤ K s) (hk : window w =o[l] K)
    (hf : ∀ᶠ s in l, f s = (D.pull C).series u s - D.series u s)
    {p₀ : (↥D.sites → A) → MvPowerSeries ι ℂ}
    {p₁ : (↥(D.pull C).sites → A) → MvPowerSeries ι ℂ}
    (h₀ : Fixed.Words l b D u p₀) (h₁ : Fixed.Words l b (D.pull C) u p₁)
    (hF : F = Fixed.reading b (D.pull C) p₁ - Fixed.reading b D p₀)
    (hflat : Depth.Flat F) (hZ : AnalyticAt ℝ Z 0)
    (he : ∀ i, Level l (S.degree X i) (threshold w K) (actual w K)
      (fun s => raw s i) (fun s j => layer s j i))
    (hg : ∃ L ≥ (1:ℝ), ∃ B ≥ (0:ℝ), ∀ i,
      Rough l (S.degree X i) (threshold w K) (actual w K) (fun s j => layer s j i) L B)
    (hobs : ∀ D j, (M D j).Observed l F j)
    (hop : Depth.Opening l b M (actual w K) S layer)
    (hc : Depth.Calibrates b F M Z (ContinuousLinearMap.id ℝ V) (fun D => S.mask D))
    (hz : ∀ z : ℕ → X, Tendsto z l (𝓝 0) → (∀ᶠ s in l, h (z s) = 0) →
      let y := fun s => D.read (P.letter (z s)) - D.read (q s)
      let a := scale y w m
      Decay l S (Z ∘ z) ∧ Graph.Decomposition l y a (Z ∘ z) (S.cut a) (S.layer a layer) ∧
        ∃ (d : ℕ → J → ℕ → ℝ) (r : ℕ → I → ℕ → ℝ),
          (∀ᶠ n in atTop, Interior l a n (d n) (r n)) ∧
          Tests l y (p ∘ z) u d D.sites ∧ Tests l y (p ∘ z) u d (C.support D.sites)) :
    Observations l b F w h Z D.read C.push raw f := by
  have ha : PositiveScale l w := ⟨hp, hw⟩
  obtain ⟨h₂, h₃, _⟩ := separation ha hK hk
  have hr := Room.of_little ha h₂ h₃ (Eventually.of_forall fun _ => Real.sqrt_nonneg _)
  refine ⟨bounded_coeff (fun i => (he i).decay hr), ?_,
    Depth.stationary_of_levels hflat hZ ha hr he hobs hop hc,
    Weight.stationary P hm hw hp hq hK hk hf he hg hz⟩
  intro i d
  rw [hF, Pi.sub_apply, map_sub]
  refine ((h₁.read i d).sub (h₀.read i d)).congr' ?_
  filter_upwards [hf] with s hs
  rw [hs, Fixed.force_sub, map_sub]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue
end
