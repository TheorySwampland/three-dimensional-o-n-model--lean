module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word.Update

/-! A unique central word limit fixes both adjacent coefficient readings for the chosen detector. -/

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

variable [Fintype A] [MeasurableSpace A]
    {I κ : Type*} {v : Filter κ} {q : κ → I → Letters A} {τ : σ → κ}
    {L : (ι →₀ ℕ) → κ → (I → ℝ) →ₗ[ℝ] ℝ}
    {P : Letter.Pattern A → MvPowerSeries ι ℝ} {D : Detector A X}
    {c : ℕ} {K : Channel c A}

omit [Fintype A] in
theorem fit {j : ℤ} (hr : Letter.Reads v q L P) (ht : Tendsto τ l v)
    (h : ∀ x d, Tendsto (fun n => coeff d (series b u n j x)) l (𝓝 (coeff d (P x)))) :
    Fits l b D (u j) (q ∘ τ) (fun d => L d ∘ τ) := by
  intro x d
  simpa only [sub_self] using! (h ⟨D.sites,x⟩ d).sub ((hr ⟨D.sites,x⟩ d).comp ht)


omit [Fintype A] [MeasurableSpace A] in
theorem at_position {j : ℤ} (hb : ∀ j S x, BoundedCoeff l (u j S x))
    (he : ∀ (U : Ultrafilter σ), ↑U ≤ l → ∀ p, Limits (U : Filter σ) b u p → p j = P) :
    ∀ x d, Tendsto (fun n => coeff d (series b u n j x)) l (𝓝 (coeff d (P x))) := by
  intro x d
  refine (tendsto_iff_ultrafilter _ _ _).mpr fun U hu => ?_
  obtain ⟨p,hp⟩ := extract b hb U hu
  rw [← he U hu p hp]
  exact hp j x d

omit [MeasurableSpace A] in
theorem next (hk : Pushes l K u)
    (he : ∀ (U : Ultrafilter σ), ↑U ≤ l → ∀ p, Limits (U : Filter σ) b u p → p 0 = P)
    (U : Ultrafilter σ) (hu : ↑U ≤ l) (p) (hp : Limits (U : Filter σ) b u p) :
    p 1 = Letter.update K _ P := by
  have hw : Pushes (U : Filter σ) K u := fun j S x k z => (hk j S x k z).mono_left hu
  rw [← he U hu p hp]
  exact hp.update hw 0

variable [MeasurableSingletonClass A]

theorem fit_pair (hr : Letter.Reads v q L P) (ht : Tendsto τ l v)
    (hb : ∀ j S x, BoundedCoeff l (u j S x)) (hk : Pushes l K u)
    (he : ∀ (U : Ultrafilter σ), ↑U ≤ l → ∀ p, Limits (U : Filter σ) b u p → p 0 = P) :
    Fits l b D (u 0) (q ∘ τ) (fun d => L d ∘ τ) ∧
    Fits l b D (u 1) (fun s i => K.push (q (τ s) i)) (fun d => L d ∘ τ) := by
  have h₀ := at_position (b := b) (j := 0) (P := P) hb he
  have h₁ := at_position (b := b) (j := 1) (P := Letter.update K _ P) hb (next hk he)
  have h := fit (u := u) (j := 0) (D := D) (b := b) hr ht h₀
  have h' := fit (u := u) (j := 1) (D := D) (b := b) (hr.next K) ht h₁
  exact ⟨h,h'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word
end
