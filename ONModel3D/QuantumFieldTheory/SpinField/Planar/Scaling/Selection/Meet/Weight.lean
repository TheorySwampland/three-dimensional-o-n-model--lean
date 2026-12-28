module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight.Geometric
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Visit

/-! Choose a single actual depth from the speed window. Use graph
estimates and the selected letter family for all stationary visits
needed in the resolution argument. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight

open Asymptotics Real Filter Finset

open Reference
open scoped Topology Classical

variable {A E H T Ω R J I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup R] [NormedSpace ℝ R]
    [Fintype A] [MeasurableSpace A] [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A]
    {b : ℕ} {C : Channel b A} {X : Detector A E} {h : E → H} {U : E → Reader A}
    {G : E → Source} {p : E → Table A} {l : Filter ℕ} {Z : E → T}
    {q : ℕ → Letters A} {w K : ℕ → ℝ} {V : Space Ω T R} {M : ℕ}
    {raw : ℕ → FormalMultilinearSeries ℝ E T} {f : ℕ → FormalMultilinearSeries ℝ E E}
    {F : ℕ → ℕ → FormalMultilinearSeries ℝ E T} {u : Expansion ℕ A E}

omit [NormedSpace ℝ E] in
theorem stationary_decay [TopologicalSpace Ω] [DiscreteTopology Ω]
    {Λ : Ω → ℝ} (hΛ : ∀ x, 0 ≤ Λ x) {δ : ℝ} (hd : 0 < δ)
    {W : E → BoundedContinuousFunction Ω R} (hW : ContinuousAt W 0) {z : ℕ → E} (hz : Tendsto z l (𝓝 0)) :
    Decay l (table R Λ hΛ) ((relax R Λ hΛ δ hd.le ∘ W) ∘ z) :=
  relax_decay hΛ hd ((hW.tendsto.comp hz).isBigO_one ℝ)

/-- The two letter tests and the graph decomposition must use the
same displacement. All positive-degree polynomials at actual visits
are chosen independently of the stationary sequence. -/
theorem stationary (P : Family C X h U G p) (hM : 2 ≤ M)
    (hw : Tendsto w l (𝓝 0)) (hp : ∀ᶠ s in l, 0 < w s)
    (hq : Tendsto (fun s => X.read (q s)) l (𝓝 (X.read (P.letter 0))))
    (hK : ∀ᶠ s in l, 0 ≤ K s) (hk : window w =o[l] K)
    (hf : ∀ᶠ s in l, f s = (X.pull C).series u s - X.series u s)
    (he : ∀ i, Level l (V.degree E i) (threshold w K) (actual w K)
      (fun s => raw s i) (fun s j => F s j i))
    (hg : ∃ L ≥ (1:ℝ), ∃ B ≥ (0:ℝ), ∀ i,
      Rough l (V.degree E i) (threshold w K) (actual w K) (fun s j => F s j i) L B)
    (hz : ∀ z : ℕ → E, Tendsto z l (𝓝 0) → (∀ᶠ s in l, h (z s) = 0) →
      let y := fun s => X.read (P.letter (z s)) - X.read (q s)
      let a := scale y w M
      Decay l V (Z ∘ z) ∧ Graph.Decomposition l y a (Z ∘ z) (V.cut a) (V.layer a F) ∧
        ∃ (d : ℕ → J → ℕ → ℝ) (r : ℕ → I → ℕ → ℝ),
          (∀ᶠ m in atTop, Interior l a m (d m) (r m)) ∧
          Tests l y (p ∘ z) u d X.sites ∧ Tests l y (p ∘ z) u d (C.support X.sites)) :
    Residue.StationaryReadings l h Z w X.read C.push raw f := by
  intro z ht h₀
  let y := fun s => X.read (P.letter (z s)) - X.read (q s)
  let a := scale y w M
  have hm : 0 < M := lt_of_lt_of_le (by decide) hM
  have hs : Small l y w := P.small ht h₀ hq hw (hp.mono fun _ hu => hu.le)
  have ha : PositiveScale l a := hs.positive hp hm
  obtain ⟨hv,hd,d,r,hi,h₁,h₂⟩ := hz z ht h₀
  have hmixed := P.mixed ht h₀ (h₁.accurate ha hi) (h₂.accurate ha hi) hf
  have hdata : Data l V (threshold w K) (actual w K) raw (Z ∘ z) F := ⟨hv,he,hg⟩
  exact ⟨y,P.letter ∘ z,M,V.cut a,V.layer a F,hM,hs.displacement,hmixed,
    hdata.estimate ha (room hs hp hm hK hk), hd.prediction ha⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight
