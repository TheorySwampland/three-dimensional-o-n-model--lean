module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word.Moving

/-! Supply the actual stationary contact and restarted increment from the moving local data. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word

open Filter Asymptotics Module Reference Meet
open Meet.Coupling Meet.Detection Meet.Posterior Meet.Trajectory Meet.Resolvent Meet.Green
open scoped Topology

variable {A X ι : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype A] [MeasurableSpace A] [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A]
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {B : Reading.Tests A E}
    {t : Base ℕ V (E →L[ℝ] ℝ)} {l : Filter ℕ} {n : ℕ → ℕ}
    {r : ℕ → FormalMultilinearSeries ℝ X (Sequence (V × (E →L[ℝ] ℝ)))}
    {P : ℤ → FormalMultilinearSeries ℝ X (V × (E →L[ℝ] ℝ))}
    {D : Detector A X} {L : Transform V (E →L[ℝ] ℝ)} {H : FormalMultilinearSeries ℝ V V}
    {q : Letters A} {Q : Reading.Sample B q} {u₀ : E →L[ℝ] ℝ}
    {z : ℕ → ℤ → Letters A} {Z₀ : ∀ s i, Reading.Sample B (z s i)}
    {Λ : Reading.Exhaustion} {a : ℕ → ℝ} {y : ℕ → X}

variable {w J : ℕ → ℝ} {m c : ℕ} {K : Channel c A}
    {R : Transform V E} {S U : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {Z : V →L[ℝ] X}
    {ρ κ : ℝ} {G : Potential S U (first H) Z ρ κ}

open Residue Meet.Weight
open Letter (Experiment)
open scoped Classical

variable [CompleteSpace V] [FiniteDimensional ℝ X] [CompleteSpace X]
    [l.NeBot] [l.IsCountablyGenerated] {Y F Ω H₀ : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H₀]
    {f : X → H₀} {sensor : X → Reader A} {src : X → Source} {tab : X → Table A}
    {Y₀ : X → Y} {W : Space Ω Y F}
    {raw : ℕ → FormalMultilinearSeries ℝ X Y}
    {layers : ℕ → ℕ → FormalMultilinearSeries ℝ X Y}
    {M : ℕ → ℕ → Depth.Sample ι ℕ Y}

/-- The actual contact uses one common experiment and the same moving
response for the stationary visit and the restarted next time. -/
theorem Equilibrium.contact (b : Basis ι ℝ X) (Φ : Reference.Family K D f sensor src tab)
    {Q : Reading.Sample B (Φ.letter 0)}
    (h : Equilibrium Q D G L R u₀)
    (hp : Kernel.Normalized H L Q.law B.mass (B.cylinders.operator D) P)
    (hfix : Common b K D (Φ.letter 0) (profile b B (Φ.letter 0) P))
    (hl : l ≤ atTop) (ht : Approach l n t Z₀ H L Q u₀)
    (hz : ∀ i S x, Tendsto (fun s => entries (z s i) S x) l (𝓝 (entries (Φ.letter 0) S x)))
    (hm : 2 ≤ m) (hw : PositiveScale l w) (hJ : ∀ᶠ s in l, 0 ≤ J s) (hj : window w =o[l] J)
    (hn : ∀ᶠ s in l, Weight.actual w J s ≤ n s)
    (hd : displacement D z =O[l] w)
    (hr : ∀ N : ℕ, (fun s => D.read (z (s+1) 0) - D.read (z s 1)) =O[l] fun s => w s^N)
    (hv : Comparison l (scale (restartDisplacement D z) w m) Z₀ Λ t (fun s => z (s+1)))
    (hZ : AnalyticAt ℝ Y₀ 0)
    (he : ∀ i, Level l (W.degree X i) (threshold w J) (Weight.actual w J)
      (fun s => raw s i) (fun s j => layers s j i))
    (hg : ∃ C ≥ (1:ℝ), ∃ B ≥ (0:ℝ), ∀ i,
      Rough l (W.degree X i) (threshold w J) (Weight.actual w J) (fun s j => layers s j i) C B)
    (hobs : ∀ k j, (M k j).Observed l
      (Experiment.drift K b D (profile b B (Φ.letter 0) P 0)) j)
    (hop : Depth.Opening l b M (Weight.actual w J) W layers)
    (hc : Depth.Calibrates b (Experiment.drift K b D (profile b B (Φ.letter 0) P 0)) M Y₀
      (ContinuousLinearMap.id ℝ Y) (fun k => W.mask k))
    (hx : ∀ x : ℕ → X, Tendsto x l (𝓝 0) → (∀ᶠ s in l, f (x s) = 0) →
      let y := fun s => D.read (Φ.letter (x s)) - D.read (z s 0)
      let a := scale y w m
      Decay l W (Y₀ ∘ x) ∧ Graph.Decomposition l y a (Y₀ ∘ x) (W.cut a) (W.layer a layers) ∧
        Comparison l a Z₀ Λ t (fun s _ => Φ.letter (x s)))
    (hnext : let d := displacement D z
      let a := scale d w m
      let x := fun s => Path.origin (raw (s+1))
      Decay l W x ∧ Graph.Decomposition l d a x (W.cut a) (W.layer a layers)) :
    ∃ r, BoundedCoeff l (t.drift (B.cylinders.operator D) r) ∧
      (∀ s, Path.origin (t.drift (B.cylinders.operator D) r s) = displacement D z s) ∧
      Observations l b (Experiment.drift K b D (profile b B (Φ.letter 0) P 0)) w f Y₀
        D.read K.push raw (t.drift (B.cylinders.operator D) r) ∧
      Path.Move.Adjacent l w (displacement D z) raw ∧
      Path.Move.Adjacent l w (displacement D z) (t.drift (B.cylinders.operator D) r) := by
  have hm' : 0 < m := by omega
  obtain ⟨r,hs,hh,hb,ho⟩ := h.moving b hp ht hz hw hJ hj hn
  obtain ⟨e,τ,hτ,hfit⟩ := hfix
  obtain ⟨h₀,h₁⟩ := hfit l _ hl hh
  have hread := detector_limit D (hz 0)
  have hstep := ht.restart hs hw hm' hJ hj hn hd hr hv
  refine ⟨r,hb,ho,Layer.contact Φ e hm hw hread hJ hj (hτ.mono_left hl) h₀ h₁ hZ he hg
    hobs hop hc ?_ hd ho hstep hnext⟩
  intro x hu hu'
  obtain ⟨h₁,h₂,h₃⟩ := hx x hu hu'
  have hy := (Φ.small hu hu' hread hw.zero (hw.pos.mono fun _ h => h.le)).displacement
  exact ⟨h₁,h₂,fun i => ht.stationary hs hw hm' hJ hj hn (p := fun s => Φ.letter (x s))
    hy (fun _ => rfl) h₃ i D.sites⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word
end
