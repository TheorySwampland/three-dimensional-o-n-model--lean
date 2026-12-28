module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word.Equilibrium

/-! A moving visit converges to the same normalized reference chosen at the stationary law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word

open Filter Asymptotics Module Reference Meet MvPowerSeries
open UniqueCFT.Rigidity.Approx (taylor coeff_taylor letter counts)
open scoped Classical Topology

variable {A X ι : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {σ : Type*} {l : Filter σ} {b : Basis ι ℝ X}
    {u : ℤ → Reference.Expansion σ A X}
    {p : ℤ → Letter.Pattern A → MvPowerSeries ι ℝ}


open Meet.Detection Meet.Posterior Meet.Trajectory Meet.Resolvent

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {B : Reading.Tests A E}
    {t : Base σ V (E →L[ℝ] ℝ)}
    {r : σ → FormalMultilinearSeries ℝ X (Sequence (V × (E →L[ℝ] ℝ)))}
    {D : Detector A X} {n : σ → ℕ}
    {P : ℤ → FormalMultilinearSeries ℝ X (V × (E →L[ℝ] ℝ))}
    {q : Letters A} {c : ℕ} {K : Channel c A}
    {a : σ → ℝ} {y : σ → X} {τ : σ → Finset Site}

open Reference.Action (Series)
open Reference.Substitution (scalar)

open Action.Series (embed lift backward)

variable {u₀ : E →L[ℝ] ℝ}

variable {R : Transform V E} {L : Transform V (E →L[ℝ] ℝ)}
    {H : FormalMultilinearSeries ℝ V V}

variable {m : Action.Mask A E} {Γ : Site → (ι →₀ ℕ) → Module.End ℝ E}
    {π : Site → Site}

variable {r₀ : ℕ → FormalMultilinearSeries ℝ X (Sequence (V × (E →L[ℝ] ℝ)))}

open Meet.Coupling

variable {S U : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {Z : V →L[ℝ] X}
    {ρ κ : ℝ} {G : Potential S U (first H) Z ρ κ} {Q : Reading.Sample B q}

open Meet.Green Meet.Clipping

variable {z : σ → ℤ → Letters A} {Z₀ : ∀ s i, Reading.Sample B (z s i)}

/-- The original moving local data, before solving for a global
response. Only the linear coefficients must be close on the window. -/
structure Approach (l : Filter σ) (n : σ → ℕ) (t : Base σ V (E →L[ℝ] ℝ))
    (Z₀ : ∀ s i, Reading.Sample B (z s i)) (H : FormalMultilinearSeries ℝ V V)
    (L : Transform V (E →L[ℝ] ℝ)) (Q : Reading.Sample B q) (u₀ : E →L[ℝ] ℝ) : Prop where
  law : t.law = Reading.laws Z₀
  constant : ∀ s i d, baseline (t.posterior s i) d B.one = d B.one
  higher : ∀ s i k w d, t.posterior s i (k+1) w d B.one = 0
  embed : Mild l (fun s i => ‖(Z₀ s i).embed‖)
  forward : Growth l t.forward
  posterior : Growth l t.posterior
  limits : Kernel.Local l t H L Q.law
  linear : ∃ δ, Tendsto δ l (𝓝 0) ∧ ∀ᶠ s in l, 0 ≤ δ s ∧ ∀ i ∈ interval (n s),
    ‖(baseline L).comp (remove B.mass u₀) -
      (baseline (t.posterior s i)).comp (remove B.mass u₀)‖ +
      (‖first H-first (t.forward s i)‖ +
        ‖feedback L Q.law-feedback (t.posterior s i) (t.law s (i+1))‖) ≤ δ s

theorem Approach.mass (a : Approach l n t Z₀ H L Q u₀) : Mass t B.mass := by
  refine ⟨?_,a.constant,a.higher⟩
  intro s i
  rw [a.law]
  exact (Z₀ s i).law_one

theorem Approach.bound (a : Approach l n t Z₀ H L Q u₀) : Mild l t.law := by
  rw [a.law]
  exact a.embed.mono (Eventually.of_forall fun s i => (Z₀ s i).norm_law)

theorem Approach.table (a : Approach l n t Z₀ H L Q u₀) (s : σ) (i : ℤ) :
    B.cylinders.table (t.law s i) = entries (z s i) := by
  rw [a.law]
  exact (Z₀ s i).entries_eq

theorem Equilibrium.expand [CompleteSpace V] [FiniteDimensional ℝ X] [CompleteSpace X]
    [l.NeBot] (h : Equilibrium Q D G L R u₀)
    (hp : Kernel.Normalized H L Q.law B.mass (B.cylinders.operator D) P)
    (hn : Tendsto n l atTop) (a : Approach l n t Z₀ H L Q u₀) :
    ∃ r, Compare.Response l n t B.mass (B.cylinders.operator D) r ∧
      Orbit.Motion l (reading V (B.cylinders.operator D)) r P := by
  obtain ⟨δ,hδ,he⟩ := a.linear
  obtain ⟨r,hr⟩ := Compare.generate h.split h.positive a.mass h.unit h.contraction
    h.detects hδ he a.bound a.forward a.posterior hn a.limits.variations
  obtain ⟨p,hh,hs⟩ := a.limits.orbit hr h.split h.positive h.contraction h.detects hn hδ he
    (t.growth a.bound a.forward a.posterior)
  have hu := hp.unique (Kernel.normalized hn hr hh hs) h.split h.positive h.contraction h.detects
  exact ⟨r,hr,hu.symm ▸ hh⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word
end
