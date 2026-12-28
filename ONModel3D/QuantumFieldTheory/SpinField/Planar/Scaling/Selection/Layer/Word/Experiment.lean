module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word.Translation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word.Normal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word.Fit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word.Projective

/-! The actual finite detector readings fit a common orbit experiment with the same weights. -/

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

variable [Fintype A] {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {B : Cylinders A E}
    {t : Base σ V E} {r : σ → FormalMultilinearSeries ℝ X (Sequence (V × E))}
    {m : E →L[ℝ] ℝ} {D : Detector A X} {n : σ → ℕ}

open Reference.Substitution

variable {P : ℤ → FormalMultilinearSeries ℝ X (V × E)}

variable [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {c : ℕ} {K : Channel c A}

omit [Nonempty A] in
theorem Limits.fit_at (h : Limits l b u p)
    (e : Letter.Experiment K b D (p 0) q) (τ : σ → e.σ) (ht : Tendsto τ l e.l)
    (hk : p 1 = Letter.update K _ (p 0)) :
    Fits l b D (u 0) (e.law ∘ τ) (fun d => e.weight d ∘ τ) ∧
    Fits l b D (u 1) (fun n i => K.push (e.law (τ n) i)) (fun d => e.weight d ∘ τ) := by
  have ha := h 1
  rw [hk] at ha
  have h₀ := fit (u := u) (j := 0) (b := b) (D := D) e.before ht (h 0)
  have h₁ := fit (u := u) (j := 1) (b := b) (D := D) (e.before.next K) ht ha
  exact ⟨h₀,h₁⟩

theorem Limits.experiment [l.NeBot] {τ : σ → Finset Site}
    (h : Limits l b (B.words t r) p)
    (hr : Orbit.Motion l (reading V (B.operator D)) r P)
    (hs : Compare.Response l n t m (B.operator D) r)
    (hp : Letter.Projective (p 0)) (hq : K.push q = q)
    (he : ∀ j x, constantCoeff (p j x) = Letter.frequency q x)
    (hk : p 1 = Letter.update K _ (p 0)) (ht : Tendsto τ l atTop) :
    ∃ (e : Letter.Experiment K b D (p 0) q) (τ' : σ → e.σ), Tendsto τ' l e.l ∧
      Fits l b D (B.words t r 0) (e.law ∘ τ') (fun d => e.weight d ∘ τ') ∧
      Fits l b D (B.words t r 1) (fun n i => K.push (e.law (τ' n) i))
        (fun d => e.weight d ∘ τ') := by
  have hc := h.carries hr (fun x => (he 1 x).trans (he 0 x).symm) hk
  let e := hp.of_orbit (b := b) (D := D) hq (he 0) hc (generator_zero b hr)
    (generator_flat b hr) _ (h.normal hs)
  have ht' : Tendsto (τ : σ → e.σ) l e.l := ht
  exact ⟨e,τ,ht',h.fit_at e τ ht' hk⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word
end
