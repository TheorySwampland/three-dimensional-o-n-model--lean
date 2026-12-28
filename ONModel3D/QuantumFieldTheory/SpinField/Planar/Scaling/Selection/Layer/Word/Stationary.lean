module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Kernel.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Origin

/-! Evaluate at the stationary background and reuse the same weights on a different visit. -/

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

omit [Nonempty A] in
theorem stationary (Q : Reading.Sample B q) {hH : H 0 = 0} {hL : baseline L Q.law = Q.law}
    (hr : Compare.Response atTop id (Kernel.stationary hH hL) B.mass
      (B.cylinders.operator D) r₀) (j : ℤ) (S : Finset Site) :
    Accurate atTop (fun _ => 0) (fun _ => 0) (fun _ => entries q)
      (B.cylinders.words (Kernel.stationary hH hL) r₀ j) S := by
  intro x R
  refine Eventually.of_forall fun m => ?_
  let t := Kernel.stationary hH hL
  have he (s : ℕ) :
      jet (B.cylinders.words t r₀ j S x) m (fun _ => 0) s = entries q S x := by
    rw [Path.Move.jet_at_zero]
    change signal t r₀ j s 0 (fun _ => 0) (B.word S x) = _
    have hf : signal t r₀ j s 0 (fun _ => 0) = Q.law := by
      simp only [signal,FormalMultilinearSeries.add_apply,_root_.add_apply,
        ContinuousLinearMap.compFormalMultilinearSeries_apply',layer_apply,hr.zero,
        _root_.zero_apply,constFormalMultilinearSeries_apply_zero,
        ContinuousMultilinearMap.uncurry0_apply]
      change Q.law + 0 = Q.law
      exact add_zero _
    rw [hf,Q.law_word]
  refine IsBigO.of_bound 0 ?_
  filter_upwards with s
  rw [he,sub_self,norm_zero,zero_mul]

omit [Fintype A] [Nonempty A] [MeasurableSingletonClass A] in
theorem Limits.transfer {t₁ : ℤ → Reference.Expansion ℕ A X}
    {v : ℤ → Reference.Expansion ℕ A X} {l' : Filter ℕ}
    {I : Type*} {e : ℕ → I → Letters A}
    {w : (ι →₀ ℕ) → ℕ → (I → ℝ) →ₗ[ℝ] ℝ}
    (h₀ : Limits atTop b t₁ p) (h : Limits l' b v p)
    (ht : l' ≤ atTop) (j : ℤ) (hf : Fits atTop b D (t₁ j) e w) :
    Fits l' b D (v j) e w := by
  intro x d
  have he := (h j ⟨D.sites,x⟩ d).sub ((h₀ j ⟨D.sites,x⟩ d).mono_left ht)
  have hv := he.add ((hf x d).mono_left ht)
  rw [sub_self,zero_add] at hv
  refine hv.congr fun s => ?_
  exact sub_add_sub_cancel _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word
end
