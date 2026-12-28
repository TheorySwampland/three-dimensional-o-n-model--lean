module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word.Equilibrium
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Reading

/-! Choose one finite posterior experiment uniformly over all subsequent approaches. -/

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

open Meet.Coupling

variable {S U : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {Z : V →L[ℝ] X}
    {ρ κ : ℝ} {G : Potential S U (first H) Z ρ κ} {Q : Reading.Sample B q}

variable [CompleteSpace V] [FiniteDimensional ℝ X] [CompleteSpace X]

/-- Choose the finite posterior experiment on the stationary law.
Exactly this experiment and the same exhaustion then work on every
visit whose limiting word profile is the one computed here. -/
theorem Equilibrium.common (h : Equilibrium Q D G L R u₀) (b : Basis ι ℝ X)
    (hp : Kernel.Normalized H L Q.law B.mass (B.cylinders.operator D) P)
    (Λ : Reading.Exhaustion) (hq : K.push q = q)
    (hm : ∀ S x, m.mark S x B.one = B.word S x)
    (hc : Action.Conditioning (previous b (reading V (B.cylinders.operator D)) P)
      (Kernel.test b R P 0) Γ π)
    (hi : Action.Insertion (previous b (reading V (B.cylinders.operator D)) P)
      (Kernel.test b R P 0) Γ m K)
    (hΓ : ∀ i j, Continuous fun x => law b Q.law P 0 i (Γ 0 j x))
    (h₀ : Γ 0 0 B.one = B.one) (h₁ : ∀ d, d ≠ 0 → Γ 0 d B.one = 0) :
    Common b K D q (profile b B q P) := by
  obtain ⟨r₀,P',hs,hr,hp'⟩ := h.reference
  have hu := hp.unique hp' h.split h.positive h.contraction h.detects
  subst P'
  have hQ : Mild atTop (Kernel.stationary h.zero h.fixed).law := Mild.const _ Q.law
  have ht : Tendsto Λ.box atTop atTop := Layer.exhaustion Λ le_rfl
  have ha := stationary Q hs
  obtain ⟨p,e,τ,hp₀,ht',hf,hf'⟩ := of_posterior b hr hs hQ hq ht tendsto_const_nhds
    tendsto_const_nhds ha Q hm hp.solves h.fixed h.transpose hc hi h.one h.higher
    h.contraction hΓ h₀ h₁
  have he := hp₀.base (B.cylinders.word_bound hQ hs.growth) tendsto_const_nhds
    tendsto_const_nhds ha
  rw [← hp₀.profile_eq hr he]
  exact Word.common e τ hp₀ ht' hf hf'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word
end
