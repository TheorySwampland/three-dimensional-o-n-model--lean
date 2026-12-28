module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Detection.Select

/-! Both stationary contacts use the original adjacent detector series from the reading expansion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer

open Asymptotics Filter Module Reference Meet Meet.Weight Residue Detection Posterior
open Resolvent Trajectory
open scoped Topology Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A X H V Ω R E J : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup R] [NormedSpace ℝ R]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup J] [NormedSpace ℝ J]
    [Fintype A] [MeasurableSpace A] [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A]
    {c : ℕ} {C : Channel c A} {D : Detector A X} {h : X → H} {U : X → Reader A}
    {G : X → Source} {p : X → Table A} {l : Filter ℕ} {Z : X → V}
    {q : ℕ → Letters A} {w K : ℕ → ℝ} {S : Space Ω V R} {m : ℕ}
    {b : Basis ι ℝ X} {F : ι → MvPowerSeries ι ℂ}
    {raw : ℕ → FormalMultilinearSeries ℝ X V}
    {layers : ℕ → ℕ → FormalMultilinearSeries ℝ X V}
    {M : ℕ → ℕ → Depth.Sample ι ℕ V}
    {B : Cylinders A J} {t : Base ℕ E J}
    {r : ℕ → FormalMultilinearSeries ℝ X (Sequence (E × J))}

omit [FiniteDimensional ℝ X] in
/-- Read the two actual arrays against the *same* stationary law. -/
theorem mixed (P : Reference.Family C D h U G p)
    {z y : ℕ → X} {a : ℕ → ℝ}
    (hz : Tendsto z l (𝓝 0)) (he : ∀ᶠ j in l, h (z j) = 0)
    (ha : ∀ i : ℤ, Accurate l y a (fun j => entries (P.letter (z j)))
      (B.words t r i) D.sites) :
    Mixed l y a D.read C.push (P.letter ∘ z) (t.drift (B.operator D) r) := by
  have hf := (P.visit hz he).mono fun _ hj => hj.1.letter.fixed
  refine ⟨hf, D.series (B.words t r 0), D.series (B.words t r 1),
    D.readout (ha 0) (Eventually.of_forall fun _ => rfl), D.readout (ha 1) ?_, ?_⟩
  · exact hf.mono fun _ hj => congrArg D.read hj.symm
  · exact Eventually.of_forall fun s => congrFun (B.drift D t r).symm s

theorem observed [l.NeBot] [l.IsCountablyGenerated] [CompleteSpace V]
    (P : Reference.Family C D h U G p) (hm : 2 ≤ m)
    (hw : PositiveScale l w)
    (hq : Tendsto (fun s => D.read (q s)) l (𝓝 (D.read (P.letter 0))))
    (hK : ∀ᶠ s in l, 0 ≤ K s) (hk : window w =o[l] K)
    {p₀ p₁ : (↥D.sites → A) → MvPowerSeries ι ℂ}
    (h₀ : Fixed.Words l b D (B.words t r 0) p₀)
    (h₁ : Fixed.Words l b D (B.words t r 1) p₁)
    (hF : F = Fixed.reading b D p₁ - Fixed.reading b D p₀)
    (hflat : Depth.Flat F) (hZ : AnalyticAt ℝ Z 0)
    (he : ∀ i, Level l (S.degree X i) (threshold w K) (actual w K)
      (fun s => raw s i) (fun s j => layers s j i))
    (hg : ∃ L ≥ (1:ℝ), ∃ B ≥ (0:ℝ), ∀ i,
      Rough l (S.degree X i) (threshold w K) (actual w K) (fun s j => layers s j i) L B)
    (hobs : ∀ D j, (M D j).Observed l F j)
    (hop : Depth.Opening l b M (actual w K) S layers)
    (hc : Depth.Calibrates b F M Z (ContinuousLinearMap.id ℝ V) (fun D => S.mask D))
    (hz : ∀ z : ℕ → X, Tendsto z l (𝓝 0) → (∀ᶠ s in l, h (z s) = 0) →
      let y := fun s => D.read (P.letter (z s)) - D.read (q s)
      let a := scale y w m
      Decay l S (Z ∘ z) ∧ Graph.Decomposition l y a (Z ∘ z) (S.cut a) (S.layer a layers) ∧
        ∀ i : ℤ, Accurate l y a (fun j => entries (P.letter (z j))) (B.words t r i) D.sites) :
    Observations l b F w h Z D.read C.push raw (t.drift (B.operator D) r) := by
  obtain ⟨h₂,h₃,_⟩ := separation hw hK hk
  have hr := Room.of_little hw h₂ h₃ (Eventually.of_forall fun _ => Real.sqrt_nonneg _)
  refine ⟨bounded_coeff (fun i => (he i).decay hr), ?_,
    Depth.stationary_of_levels hflat hZ hw hr he hobs hop hc, ?_⟩
  · rw [hF]
    exact h₀.drift h₁ (Eventually.of_forall fun s => congrFun (B.drift D t r).symm s)
  intro z ht h
  let y := fun s => D.read (P.letter (z s)) - D.read (q s)
  let a := scale y w m
  have hm' : 0 < m := lt_of_lt_of_le (by decide) hm
  have hs : Small l y w := P.small ht h hq hw.zero (hw.pos.mono fun _ hu => hu.le)
  have ha : PositiveScale l a := hs.positive hw.pos hm'
  obtain ⟨hv,hd,hu⟩ := hz z ht h
  have hdata : Data l S (threshold w K) (actual w K) raw (Z ∘ z) layers := ⟨hv,he,hg⟩
  exact ⟨y,P.letter ∘ z,m,S.cut a,S.layer a layers,hm,hs.displacement,mixed P ht h hu,
    hdata.estimate ha (room hs hw.pos hm' hK hk), hd.prediction ha⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer
end
