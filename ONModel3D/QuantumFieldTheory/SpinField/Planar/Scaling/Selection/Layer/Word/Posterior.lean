module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Kernel.Stationary

/-! Use the posterior coefficient equations to construct one experiment along the detected trajectory. -/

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

/-- Build the experiment from the dual stationary equations. The
ordinary test operator is the full posterior evaluated along the
limiting potential, with no additional convolution hypothesis. -/
theorem of_posterior [l.NeBot] (b : Basis ι ℝ X)
    (hr : Orbit.Motion l (reading V (B.cylinders.operator D)) r P)
    (hs : Compare.Response l n t B.mass (B.cylinders.operator D) r)
    (hQ : Mild l t.law) (hq : K.push q = q) (ht : Tendsto τ l atTop)
    (hy : Tendsto y l (𝓝 0)) (ha : Tendsto a l (𝓝 0))
    (h : ∀ j S, Accurate l y a (fun _ => entries q) (B.cylinders.words t r j) S)
    (Q : Reading.Sample B q) (hm : ∀ S x, m.mark S x B.one = B.word S x)
    (ho : Orbit.Solves (left H L Q.law) (right L) (update H L Q.law) P)
    (hv : baseline L Q.law = Q.law)
    (hd : ∀ k v d x, L k v d x = d (R k v x))
    (hc : Action.Conditioning (previous b (reading V (B.cylinders.operator D)) P)
      (Kernel.test b R P 0) Γ π)
    (hi : Action.Insertion (previous b (reading V (B.cylinders.operator D)) P)
      (Kernel.test b R P 0) Γ m K)
    (hR : R 0 0 B.one = B.one) (hR' : ∀ k v, R (k+1) v B.one = 0)
    (hC : ‖(baseline L).comp (Coupling.remove B.mass u₀)‖ < 1)
    (hΓ : ∀ i j, Continuous fun x => law b Q.law P 0 i (Γ 0 j x))
    (h₀ : Γ 0 0 B.one = B.one) (h₁ : ∀ d, d ≠ 0 → Γ 0 d B.one = 0) :
    ∃ (p : ℤ → Letter.Pattern A → MvPowerSeries ι ℝ)
      (e : Letter.Experiment K b D (p 0) q) (τ' : σ → e.σ),
      Limits l b (B.cylinders.words t r) p ∧ Tendsto τ' l e.l ∧
      Fits l b D (B.cylinders.words t r 0) (e.law ∘ τ') (fun d => e.weight d ∘ τ') ∧
      Fits l b D (B.cylinders.words t r 1) (fun n i => K.push (e.law (τ' n) i))
        (fun d => e.weight d ∘ τ') := by
  have hT := (Kernel.test_zero b R P 0 B.one).trans hR
  have ht' := Kernel.test_constant b hR' P 0
  have he := test_law b ho hv hr.centered hd
  exact of_operator b hr hs hQ hq ht hy ha h Q hm hc hi hT ht' hC
    (test_transpose b P hd) hΓ h₀ h₁ he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word
end
