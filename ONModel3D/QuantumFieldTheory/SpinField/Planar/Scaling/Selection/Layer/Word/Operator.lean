module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word.Propagate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word.Bayes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Action.Bayes

/-! Construct the real orbit experiment using ordinary posterior coefficient actions. -/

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

variable {u₀ : E →L[ℝ] ℝ} {T : (ι →₀ ℕ) → Module.End ℝ E}

variable {m : Action.Mask A E} {Γ : Site → (ι →₀ ℕ) → Module.End ℝ E}
    {π : Site → Site} {C₀ : (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ}

/-- Build the adjacent experiment directly on the given ordinary test
space. There is no need to supply a formal reverse system, a decay
estimate for it, or an independent forward trajectory. -/
theorem of_operator [l.NeBot] (b : Basis ι ℝ X)
    (hr : Orbit.Motion l (reading V (B.cylinders.operator D)) r P)
    (hs : Compare.Response l n t B.mass (B.cylinders.operator D) r)
    (hQ : Mild l t.law) (hq : K.push q = q) (ht : Tendsto τ l atTop)
    (hy : Tendsto y l (𝓝 0)) (ha : Tendsto a l (𝓝 0))
    (h : ∀ j S, Accurate l y a (fun _ => entries q) (B.cylinders.words t r j) S)
    (Q : Reading.Sample B q) (hm : ∀ S x, m.mark S x B.one = B.word S x)
    (hc : Action.Conditioning (previous b (reading V (B.cylinders.operator D)) P) T Γ π)
    (hi : Action.Insertion (previous b (reading V (B.cylinders.operator D)) P) T Γ m K)
    (hT : T 0 B.one = B.one) (hT' : ∀ d, d ≠ 0 → T d B.one = 0)
    (hC : ‖C₀.comp (Coupling.remove B.mass u₀)‖ < 1)
    (hC' : ∀ d x, C₀ d x = d (T 0 x))
    (hΓ : ∀ i j, Continuous fun x => law b Q.law P 0 i (Γ 0 j x))
    (h₀ : Γ 0 0 B.one = B.one) (h₁ : ∀ d, d ≠ 0 → Γ 0 d B.one = 0)
    (he : ∀ d x, law b Q.law P 0 d x =
      ∑ a ∈ Finset.antidiagonal d, law b Q.law P 1 a.1 (T a.2 x)) :
    ∃ (p : ℤ → Letter.Pattern A → MvPowerSeries ι ℝ)
      (e : Letter.Experiment K b D (p 0) q) (τ' : σ → e.σ),
      Limits l b (B.cylinders.words t r) p ∧ Tendsto τ' l e.l ∧
      Fits l b D (B.cylinders.words t r 0) (e.law ∘ τ') (fun d => e.weight d ∘ τ') ∧
      Fits l b D (B.cylinders.words t r 1) (fun n i => K.push (e.law (τ' n) i))
        (fun d => e.weight d ∘ τ') := by
  have hz := Letter.step_zero (generator_zero b hr)
  have hb := previous_zero b hr
  have hu := undo b hr
  have hv := law_reverse b hr he
  have hh := hi.bayes hc hz hb hu hv
  have hd := hc.decays hz hb hu hv hC hC' hT hΓ h₀ h₁
  have hx := Series.fixed hb hT hT'
  exact of_bayes b hr hs hQ hq ht hy ha h hh hd hx (marked b Q P hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word
end
