module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Word

/-! Integrate one smeared label last. A word with one more smeared label is the integral of the word with this label at a point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
open Harmonic (Label)
open Harmonic.Limit (value sample)
open Harmonic.Spatial (index)
open scoped Topology
variable {l l' ι : Type} [Fintype l] [Fintype l'] {U : Ultrafilter ι} {v : ι → ℕ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ}

theorem gaze_peel (e : Fin n ⊕ l' ≃ Fin (n+1) ⊕ l) {q : Fin (n+1) ⊕ l → Label} {p : Fin (n+1) → Point 2 → ℝ}
    {Z : l → Point 2} (Z' : Point 2 → l' → Point 2)
    (hZ : ∀ y X, (Sum.elim (Fin.cons y X : Fin (n+1) → Point 2) Z) ∘ e = Sum.elim X (Z' y))
    (hi : Integrable fun X => weighted ν (U:Filter ι) v p q (Sum.elim X Z)) :
    Integrable (fun y => p 0 y*gaze ν U v (fun k => p k.succ) (q ∘ e) (Z' y)) ∧
      gaze ν U v p q Z = ∫ y, p 0 y*gaze ν U v (fun k => p k.succ) (q ∘ e) (Z' y) ∧
        ∀ᵐ y, p 0 y ≠ 0 → Integrable fun X =>
          weighted ν (U:Filter ι) v (fun k => p k.succ) (q ∘ e) (Sum.elim X (Z' y)) := by
  let s := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Point 2) 0
  have hs : MeasurePreserving s := volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => Point 2) 0
  let f : Point 2 × (Fin n → Point 2) → ℝ := fun P => p 0 P.1*
    weighted ν (U:Filter ι) v (fun k => p k.succ) (q ∘ e) (Sum.elim P.2 (Z' P.1))
  have hf (X : Fin (n+1) → Point 2) : f (s X) = weighted ν (U:Filter ι) v p q (Sum.elim X Z) := by
    have h₁ : s X = (X 0,fun k => X k.succ) := rfl
    have h₂ : (Fin.cons (X 0) (fun k => X k.succ) : Fin (n+1) → Point 2) = X := Fin.cons_self_tail X
    have h₃ := hZ (X 0) fun k => X k.succ
    rw [h₂] at h₃
    have h₄ : value ν (U:Filter ι) v (q ∘ e) ((Sum.elim X Z) ∘ e) = value ν (U:Filter ι) v q (Sum.elim X Z) := by
      have hs : (fun i => sample ν (q ∘ e) (v i) ((Sum.elim X Z) ∘ e)) = fun i => sample ν q (v i) (Sum.elim X Z) :=
        funext fun i => Harmonic.Limit.reindex e (2^(v i)) ν q (index (v i) ∘ Sum.elim X Z)
      rw [value,value,hs]
    rw [h₁]
    simp only [f,weighted,Sum.elim_inl]
    rw [← h₃,h₄,Fin.prod_univ_succ (f := fun k => p k (X k)),mul_assoc]
  have hi' : Integrable f (volume.prod volume) := by
    refine (hs.integrable_comp_emb s.measurableEmbedding).mp (hi.congr (.of_forall fun X => ?_))
    exact (hf X).symm
  have hg (y : Point 2) : ∫ X, f (y,X) = p 0 y*gaze ν U v (fun k => p k.succ) (q ∘ e) (Z' y) :=
    by simp only [f]; rw [integral_const_mul]; rfl
  refine ⟨hi'.integral_prod_left.congr (.of_forall hg),?_,hi'.prod_right_ae.mono fun y hy h₀ => ?_⟩
  swap
  · refine (hy.const_mul (p 0 y)⁻¹).congr (.of_forall fun X => ?_)
    simp only [f]
    rw [inv_mul_cancel_left₀ h₀]
  rw [gaze,← integral_congr_ae (.of_forall hg),← integral_prod _ hi']
  exact (integral_congr_ae (.of_forall fun X => (hf X).symm)).trans (hs.integral_comp s.measurableEmbedding f)

/-- An integral over one point as an integral over a family with one label. -/
theorem integral_unit (f : Point 2 → ℝ) : ∫ X : Unit → Point 2, f (X ()) = ∫ y, f y :=
  (volume_preserving_funUnique Unit (Point 2)).integral_comp (MeasurableEquiv.funUnique Unit (Point 2)).measurableEmbedding f

/-- The smeared labels may be renamed. -/
theorem gaze_rename {κ κ' : Type} [Fintype κ] [Fintype κ'] (e : κ ≃ κ') (p : κ' → Point 2 → ℝ) (q : κ' ⊕ l → Label)
    (Z : l → Point 2) : gaze ν U v (p ∘ e) (q ∘ Sum.map e id) Z = gaze ν U v p q Z := by
  let s := MeasurableEquiv.piCongrLeft (fun _ : κ' => Point 2) e
  have hp := volume_measurePreserving_piCongrLeft (fun _ : κ' => Point 2) e
  have hs (X : κ → Point 2) (j : κ) : s X (e j) = X j := Equiv.piCongrLeft_apply_apply (fun _ : κ' => Point 2) e X j
  rw [gaze,gaze,← hp.integral_comp' (g := fun X => weighted ν (U:Filter ι) v p q (Sum.elim X Z))]
  refine integral_congr_ae (.of_forall fun X => ?_)
  change _ = weighted ν (U:Filter ι) v p q (Sum.elim (s X) Z)
  let E := Equiv.sumCongr e (Equiv.refl l)
  have h₁ : Sum.elim X Z = (Sum.elim (s X) Z) ∘ E := by
    funext j; rcases j with j | j
    · exact (hs X j).symm
    · rfl
  have h₂ : value ν (U:Filter ι) v (q ∘ Sum.map e id) ((Sum.elim (s X) Z) ∘ E) = value ν (U:Filter ι) v q (Sum.elim (s X) Z) := by
    have hs : (fun i => sample ν (q ∘ E) (v i) ((Sum.elim (s X) Z) ∘ E)) = fun i => sample ν q (v i) (Sum.elim (s X) Z) :=
      funext fun i => Harmonic.Limit.reindex E (2^(v i)) ν q (index (v i) ∘ Sum.elim (s X) Z)
    change value ν (U:Filter ι) v (q ∘ E) _ = _
    rw [value,value,hs]
  simp only [weighted]
  rw [h₁,h₂]
  exact congrArg (·*_) (e.prod_comp fun k => p k ((Sum.elim (s X) Z) (.inl k)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
