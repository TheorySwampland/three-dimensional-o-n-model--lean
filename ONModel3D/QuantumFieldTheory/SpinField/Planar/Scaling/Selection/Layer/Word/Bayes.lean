module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word.Reverse

/-! Build the common experiment from the original reverse prediction and single-site Bayes identities. -/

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

open Letter.Reverse
open Reference.Substitution

variable {W Y : Type*} [AddCommGroup W] [Module (MvPowerSeries ι ℝ) W]

theorem of_bayes [l.NeBot] (b : Basis ι ℝ X)
    (hr : Orbit.Motion l (reading V (B.cylinders.operator D)) r P)
    (hs : Compare.Response l n t B.mass (B.cylinders.operator D) r)
    (hQ : Mild l t.law) (hq : K.push q = q) (ht : Tendsto τ l atTop)
    (hy : Tendsto y l (𝓝 0)) (ha : Tendsto a l (𝓝 0))
    (h : ∀ j S, Accurate l y a (fun _ => entries q) (B.cylinders.words t r j) S)
    {R : System (generator b (reading V (B.cylinders.operator D)) P) Y W}
    {E₀ : Events A ι W} (hb : Bayes K R E₀) (hd : R.Decays)
    {u₀ : W} (hu : R.backward u₀ = u₀)
    (hv : ∀ (S : Finset Site) (x : ↥S → A), R.value (E₀.mark S x u₀) =
      C (entries q S x) + scalar b
        ((test V B.cylinders ⟨S,x⟩).compFormalMultilinearSeries (P 0))) :
    ∃ (p : ℤ → Letter.Pattern A → MvPowerSeries ι ℝ)
      (e : Letter.Experiment K b D (p 0) q) (τ' : σ → e.σ),
      Limits l b (B.cylinders.words t r) p ∧ Tendsto τ' l e.l ∧
      Fits l b D (B.cylinders.words t r 0) (e.law ∘ τ') (fun d => e.weight d ∘ τ') ∧
      Fits l b D (B.cylinders.words t r 1) (fun n i => K.push (e.law (τ' n) i))
        (fun d => e.weight d ∘ τ') := by
  obtain ⟨p,hp⟩ := consistent b hs hQ hy ha h
  have he := hp.base (B.cylinders.word_bound hQ hs.growth) hy ha h
  have hk := hp.reverse hr he hb hd hu hv
  obtain ⟨e,τ',ht',h₀,h₁⟩ := hp.experiment hr hs (hp.projective 0) hq he hk ht
  exact ⟨p,e,τ',hp,ht',h₀,h₁⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word
end
