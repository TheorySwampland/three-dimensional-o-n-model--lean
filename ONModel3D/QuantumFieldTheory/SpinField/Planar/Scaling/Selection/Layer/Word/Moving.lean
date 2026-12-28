module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word.Window

/-! Supply the chosen profile at every moving visit on the actual magnetic graph depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word

open Filter Asymptotics Module Reference Meet
open Meet.Coupling Meet.Detection Meet.Posterior Meet.Trajectory Meet.Resolvent Meet.Green
open scoped Topology

variable {A X ι : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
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

omit [MeasurableSingletonClass A] in
theorem detector_limit (D : Detector A X)
    (hz : ∀ S x, Tendsto (fun s => entries (z s 0) S x) l (𝓝 (entries q S x))) :
    Tendsto (fun s => D.read (z s 0)) l (𝓝 (D.read q)) := by
  simp only [Detector.read,Detector.eval]
  exact tendsto_finsetSum _ fun x _ => (hz D.sites x).smul_const _

/-- The window used by the magnetic graphs already exhausts every
fixed row. A single moving inverse therefore gives all the limiting
word coefficients and the actual drift. -/
theorem Equilibrium.moving [CompleteSpace V] [FiniteDimensional ℝ X] [CompleteSpace X]
    [l.NeBot] (h : Equilibrium Q D G L R u₀) (b : Basis ι ℝ X)
    (hp : Kernel.Normalized H L Q.law B.mass (B.cylinders.operator D) P)
    (ht : Approach l n t Z₀ H L Q u₀)
    (hz : ∀ i S x, Tendsto (fun s => entries (z s i) S x) l (𝓝 (entries q S x)))
    (hw : PositiveScale l w) (hJ : ∀ᶠ s in l, 0 ≤ J s) (hj : window w =o[l] J)
    (hn : ∀ᶠ s in l, Weight.actual w J s ≤ n s) :
    ∃ r, Compare.Response l n t B.mass (B.cylinders.operator D) r ∧
      Limits l b (B.cylinders.words t r) (profile b B q P) ∧
      BoundedCoeff l (t.drift (B.cylinders.operator D) r) ∧
      ∀ s, Path.origin (t.drift (B.cylinders.operator D) r s) = displacement D z s := by
  obtain ⟨r,hs,hr⟩ := h.expand hp (depth_top hw hJ hj hn) ht
  exact ⟨r,hs,ht.of_entries b hs hr hz,Base.drift_bound ht.bound hs.growth _,ht.origin hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word
end
