module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word.Stationary

/-! An explicit stationary profile and one experiment for every converging family of actual words. -/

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

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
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

/-- The same collection of formal probabilities is used at every visit. -/
def profile (b : Basis ι ℝ X) (B : Reading.Tests A E) (q : Letters A)
    (P : ℤ → FormalMultilinearSeries ℝ X (V × (E →L[ℝ] ℝ)))
    (j : ℤ) (x : Letter.Pattern A) :=
  C (Letter.frequency q x) + scalar b
    ((test V B.cylinders x).compFormalMultilinearSeries (P j))

omit [Nonempty A] [MeasurableSingletonClass A] in
theorem Limits.profile_eq [l.NeBot] (hp : Limits l b (B.cylinders.words t r) p)
    (hr : Orbit.Motion l (reading V (B.cylinders.operator D)) r P)
    (he : ∀ j x, constantCoeff (p j x) = Letter.frequency q x) :
    p = profile b B q P := by
  funext j x
  rw [hp.symbol hr,he]
  rfl

omit [Nonempty A] [MeasurableSingletonClass A] in
theorem profile_limit [l.NeBot] (b : Basis ι ℝ X)
    (hr : Orbit.Motion l (reading V (B.cylinders.operator D)) r P)
    (hs : Compare.Response l n t B.mass (B.cylinders.operator D) r)
    (hQ : Mild l t.law) (hy : Tendsto y l (𝓝 0)) (ha : Tendsto a l (𝓝 0))
    (h : ∀ j S, Accurate l y a (fun _ => entries q) (B.cylinders.words t r j) S) :
    Limits l b (B.cylinders.words t r) (profile b B q P) := by
  obtain ⟨p,hp⟩ := consistent b hs hQ hy ha h
  have he := hp.base (B.cylinders.word_bound hQ hs.growth) hy ha h
  rw [← hp.profile_eq hr he]
  exact hp

def Common (b : Basis ι ℝ X) (K : Channel c A) (D : Detector A X) (q : Letters A)
    (p : ℤ → Letter.Pattern A → MvPowerSeries ι ℝ) : Prop :=
  ∃ (e : Letter.Experiment K b D (p 0) q) (τ : ℕ → e.σ), Tendsto τ atTop e.l ∧
    ∀ (l : Filter ℕ) (v : ℤ → Reference.Expansion ℕ A X), l ≤ atTop → Limits l b v p →
      Fits l b D (v 0) (e.law ∘ τ) (fun d => e.weight d ∘ τ) ∧
      Fits l b D (v 1) (fun n i => K.push (e.law (τ n) i)) (fun d => e.weight d ∘ τ)

omit [Nonempty A] in
theorem common {t₁ : ℤ → Reference.Expansion ℕ A X}
    (e : Letter.Experiment K b D (p 0) q) (τ : ℕ → e.σ)
    (hp : Limits atTop b t₁ p) (ht : Tendsto τ atTop e.l)
    (h₀ : Fits atTop b D (t₁ 0) (e.law ∘ τ) (fun d => e.weight d ∘ τ))
    (h₁ : Fits atTop b D (t₁ 1) (fun n i => K.push (e.law (τ n) i))
      (fun d => e.weight d ∘ τ)) : Common b K D q p :=
  ⟨e,τ,ht,fun _ _ hl hv => ⟨hp.transfer hv hl 0 h₀,hp.transfer hv hl 1 h₁⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word
end
