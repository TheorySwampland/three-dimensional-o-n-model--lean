module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Label.Exact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word.Moving

/-! The moving inverse can be chosen with the same limiting
profile and an exact equation throughout its window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Label

open Layer.Word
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

theorem moving [CompleteSpace V] [FiniteDimensional ℝ X] [CompleteSpace X]
    [l.NeBot] (h : Equilibrium Q D G L R u₀) (b : Basis ι ℝ X)
    (hp : Kernel.Normalized H L Q.law B.mass (B.cylinders.operator D) P)
    (ht : Approach l n t Z₀ H L Q u₀)
    (hz : ∀ i S x, Tendsto (fun s => entries (z s i) S x) l (𝓝 (entries q S x)))
    (hw : PositiveScale l w) (hJ : ∀ᶠ s in l, 0 ≤ J s) (hj : window w =o[l] J)
    (hn : ∀ᶠ s in l, Weight.actual w J s ≤ n s) :
    ∃ r, Compare.Response l n t B.mass (B.cylinders.operator D) r ∧
      Limits l b (B.cylinders.words t r) (profile b B q P) ∧
      Exact l n t r := by
  have htop := depth_top hw hJ hj hn
  obtain ⟨δ,hδ,he⟩ := ht.linear
  obtain ⟨r,hr,hx⟩ := generate h.split h.positive ht.mass h.unit h.contraction
    h.detects hδ he ht.bound ht.forward ht.posterior htop ht.limits.variations
  obtain ⟨p,hh,hs⟩ := ht.limits.orbit hr h.split h.positive h.contraction h.detects htop hδ he
    (t.growth ht.bound ht.forward ht.posterior)
  have hu := hp.unique (Kernel.normalized htop hr hh hs) h.split h.positive h.contraction h.detects
  exact ⟨r,hr,ht.of_entries b hr (hu.symm ▸ hh) hz,hx⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Label
end
