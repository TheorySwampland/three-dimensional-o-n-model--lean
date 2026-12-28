module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Observed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Experiment

/-! Use one pattern experiment, graph table and detector for stationary contact and the next visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer

open Asymptotics Filter Module Reference Meet Meet.Weight Residue Detection Posterior
open Resolvent Trajectory
open scoped Topology Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A X : Type} {H V Ω R E J : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup R] [NormedSpace ℝ R]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup J] [NormedSpace ℝ J]
    [Fintype A] [MeasurableSpace A] [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A]
    {c : ℕ} {C : Channel c A} {D : Detector A X} {h : X → H} {U : X → Reader A}
    {G : X → Source} {p : X → Table A} {l : Filter ℕ} {Z : X → V}
    {q : ℕ → ℤ → Letters A} {w K : ℕ → ℝ} {S : Space Ω V R} {m : ℕ}
    {b : Basis ι ℝ X} {p₀ : Letter.Pattern A → MvPowerSeries ι ℝ}
    {raw : ℕ → FormalMultilinearSeries ℝ X V}
    {layers : ℕ → ℕ → FormalMultilinearSeries ℝ X V}
    {M : ℕ → ℕ → Depth.Sample ι ℕ V}
    {B : Cylinders A J} {t : Base ℕ E J}
    {r : ℕ → FormalMultilinearSeries ℝ X (Sequence (E × J))}

open Letter (Experiment)
open Selection.Path (origin)
open Selection.Path.Move (Agree values)

def displacement (D : Detector A X) (q : ℕ → ℤ → Letters A) (n : ℕ) : X :=
  D.read (q n 1) - D.read (q n 0)

theorem contact [l.NeBot] [l.IsCountablyGenerated] [CompleteSpace V]
    (P : Reference.Family C D h U G p) (e : Experiment C b D p₀ (P.letter 0))
    (hm : 2 ≤ m) (hw : PositiveScale l w)
    (hq : Tendsto (fun s => D.read (q s 0)) l (𝓝 (D.read (P.letter 0))))
    (hK : ∀ᶠ s in l, 0 ≤ K s) (hk : window w =o[l] K)
    {τ : ℕ → e.σ} (ht : Tendsto τ l e.l)
    (h₀ : Fits l b D (B.words t r 0) (e.law ∘ τ) (fun d => e.weight d ∘ τ))
    (h₁ : Fits l b D (B.words t r 1) (fun n i => C.push (e.law (τ n) i))
      (fun d => e.weight d ∘ τ))
    (hZ : AnalyticAt ℝ Z 0)
    (he : ∀ i, Level l (S.degree X i) (threshold w K) (actual w K)
      (fun s => raw s i) (fun s j => layers s j i))
    (hg : ∃ L ≥ (1:ℝ), ∃ B ≥ (0:ℝ), ∀ i,
      Rough l (S.degree X i) (threshold w K) (actual w K) (fun s j => layers s j i) L B)
    (hobs : ∀ k j, (M k j).Observed l (Experiment.drift C b D p₀) j)
    (hop : Depth.Opening l b M (actual w K) S layers)
    (hc : Depth.Calibrates b (Experiment.drift C b D p₀) M Z (ContinuousLinearMap.id ℝ V)
      (fun k => S.mask k))
    (hz : ∀ z : ℕ → X, Tendsto z l (𝓝 0) → (∀ᶠ s in l, h (z s) = 0) →
      let y := fun s => D.read (P.letter (z s)) - D.read (q s 0)
      let a := scale y w m
      Decay l S (Z ∘ z) ∧ Graph.Decomposition l y a (Z ∘ z) (S.cut a) (S.layer a layers) ∧
        ∀ i : ℤ, Accurate l y a (fun j => entries (P.letter (z j))) (B.words t r i) D.sites)
    (hd : displacement D q =O[l] w)
    (hu : ∀ s, origin (t.drift (B.operator D) r s) = displacement D q s)
    (hs : let d := displacement D q
      let a := scale d w m
      Agree l a (values (t.drift (B.operator D) r) (fun _ => d)) (fun _ n => d (n+1)))
    (hn : let d := displacement D q
      let a := scale d w m
      let z := fun n => origin (raw (n+1))
      Decay l S z ∧ Graph.Decomposition l d a z (S.cut a) (S.layer a layers)) :
    Observations l b (Experiment.drift C b D p₀) w h Z D.read C.push raw
      (t.drift (B.operator D) r) ∧
    Path.Move.Adjacent l w (displacement D q) raw ∧
    Path.Move.Adjacent l w (displacement D q) (t.drift (B.operator D) r) := by
  obtain ⟨hp,hp'⟩ := two_readings e.before ht h₀ h₁
  have hm' : 0 < m := lt_of_lt_of_le (by decide) hm
  refine ⟨observed (q := fun s => q s 0) P hm hw hq hK hk hp hp'
    (Experiment.drift_reading C b D p₀) (Depth.flat e.drift_zero e.drift_flat) hZ he hg
    hobs hop hc hz,?_,?_⟩
  · exact Path.Move.Adjacent.of_graph hw hd hm' hK hk (Eventually.of_forall fun _ => rfl)
      ⟨hn.1,he,hg⟩ hn.2
  · exact next (read := D.read) (q := q) (Path.Move.scale_bound hw.zero hd hm') hu hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer
end
