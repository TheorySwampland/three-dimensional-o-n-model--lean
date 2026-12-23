module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Word

/-! Relabelling, charge conjugation, translation and rotation of the limits of smeared words, and their additivity in one window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
open Harmonic (Label kernel)
open Harmonic.Limit (Joint value sample)
open Harmonic.Spatial (point index)
open scoped Topology
variable {κ l ι : Type} [Fintype κ] [Fintype l] {U : Ultrafilter ι} {v : ι → ℕ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {η c : ℝ} {p : κ → Point 2 → ℝ} {q : κ ⊕ l → Label}
  {Z : l → Point 2} {a a' b : Point 2 → ℝ}

theorem value_relabel {k k' : Type} [Fintype k] [Fintype k'] (e : k ≃ k') (q : k' → Label) (Y : k' → Point 2) :
    value ν (U:Filter ι) v (q ∘ e) (Y ∘ e) = value ν (U:Filter ι) v q Y := by
  have hs : (fun i => sample ν (q ∘ e) (v i) (Y ∘ e)) = fun i => sample ν q (v i) Y :=
    funext fun i => Harmonic.Limit.reindex e (2^(v i)) ν q (index (v i) ∘ Y)
  rw [value,value,hs]

theorem value_flip {k : Type} [Fintype k] (q : k → Label) (Y : k → Point 2) :
    value ν (U:Filter ι) v (fun j => (q j).flip) Y = value ν (U:Filter ι) v q Y := by
  have hs : (fun i => sample ν (fun j => (q j).flip) (v i) Y) = fun i => sample ν q (v i) Y := funext fun i => by
    have h₁ : Harmonic.product (fun j => (q j).flip) (index (v i) ∘ Y) = (Harmonic.product q (index (v i) ∘ Y))⁻¹ := by
      simp only [Harmonic.product,Label.atom_flip,Finset.prod_inv_distrib]
    simp only [sample,kernel,Harmonic.value,Harmonic.norm,Harmonic.scale,Label.unit_flip,h₁]
    rw [Dipole.corr_inv]
  rw [value,value,hs]

/-- A common translation of all windows and points. -/
theorem gaze_move (h : Joint ν η U v) (d : Point 2) (hZ : Function.Injective Z) :
    gaze ν U v (fun k => move d (p k)) q (fun j => Z j+d) = gaze ν U v p q Z := by
  have hs : ∫ X : κ → Point 2, weighted ν (U:Filter ι) v (fun k => move d (p k)) q (Sum.elim X fun j => Z j+d) =
      ∫ X : κ → Point 2, weighted ν (U:Filter ι) v (fun k => move d (p k)) q
        (Sum.elim (X+fun _ => d) fun j => Z j+d) := (integral_add_right_eq_self _ (fun _ => d : κ → Point 2)).symm
  rw [gaze,hs]
  refine integral_congr_ae ((ae_separated (κ := κ) hZ).mono fun X hX => ?_)
  have e : (Sum.elim (X+fun _ => d) fun j => Z j+d) = fun j => (Sum.elim X Z) j+d := by
    funext j; rcases j with j | j <;> rfl
  simp only [weighted,e]
  rw [value_move h q hX]
  simp only [move,add_sub_cancel_right]

/-- A common rotation of all windows and points. -/
theorem gaze_turn (h : Joint ν η U v) (hη : 0 < η) (hη' : η < 1/8) {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q.transpose*Q = 1) (hZ : Function.Injective Z) :
    gaze ν U v (fun k x => p k (Q.mulVec x)) q Z = gaze ν U v p q fun j => Q.mulVec (Z j) := by
  let e := ConstructiveQFT.Model.Ising3D.ScalingLimit.rotationPointEquiv Q hQ
  have hp := volume_preserving_pi (fun _ : κ => Harmonic.Magnetic.preserving hQ)
  let E : (κ → Point 2) ≃ₜ (κ → Point 2) := Homeomorph.piCongrRight fun _ => e.toHomeomorph
  have hs := hp.integral_comp E.measurableEmbedding fun X =>
    weighted ν (U:Filter ι) v p q (Sum.elim X fun j => Q.mulVec (Z j))
  rw [gaze,gaze,← hs]
  refine integral_congr_ae ((ae_separated (κ := κ) hZ).mono fun X hX => ?_)
  have e' : (Sum.elim (fun k => Q.mulVec (X k)) fun j => Q.mulVec (Z j)) = fun j => Q.mulVec ((Sum.elim X Z) j) := by
    funext j; rcases j with j | j <;> rfl
  change _ = weighted ν (U:Filter ι) v p q (Sum.elim (fun k => Q.mulVec (X k)) fun j => Q.mulVec (Z j))
  simp only [weighted,e']
  rw [value_turn h hη hη' q hX hQ]

theorem gaze_add {q : Fin 2 ⊕ l → Label} (h₁ : Integrable fun X => weighted ν (U:Filter ι) v ![a,b] q (Sum.elim X Z))
    (h₂ : Integrable fun X => weighted ν (U:Filter ι) v ![a',b] q (Sum.elim X Z)) :
    gaze ν U v ![a+a',b] q Z = gaze ν U v ![a,b] q Z+gaze ν U v ![a',b] q Z := by
  rw [gaze,gaze,gaze,← integral_add h₁ h₂]
  refine integral_congr_ae (.of_forall fun X => ?_)
  simp only [weighted,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,Pi.add_apply]
  ring

theorem gaze_smul {q : Fin 2 ⊕ l → Label} (c : ℝ) :
    gaze ν U v ![c • a,b] q Z = c*gaze ν U v ![a,b] q Z := by
  rw [gaze,gaze,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun X => ?_)
  simp only [weighted,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,Pi.smul_apply,smul_eq_mul]
  ring

theorem gaze_one_add {q : Unit ⊕ l → Label} (h₁ : Integrable fun X => weighted ν (U:Filter ι) v (fun _ => a) q (Sum.elim X Z))
    (h₂ : Integrable fun X => weighted ν (U:Filter ι) v (fun _ => b) q (Sum.elim X Z)) :
    gaze ν U v (fun _ => a+b) q Z = gaze ν U v (fun _ => a) q Z+gaze ν U v (fun _ => b) q Z := by
  rw [gaze,gaze,gaze,← integral_add h₁ h₂]
  refine integral_congr_ae (.of_forall fun X => ?_)
  simp only [weighted,Fintype.prod_unique,Pi.add_apply]
  ring

theorem gaze_one_smul {q : Unit ⊕ l → Label} (c : ℝ) :
    gaze ν U v (fun _ => c • a) q Z = c*gaze ν U v (fun _ => a) q Z := by
  rw [gaze,gaze,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun X => ?_)
  simp only [weighted,Fintype.prod_unique,Pi.smul_apply,smul_eq_mul]
  ring

/-- Exchange the two smeared legs, together with a relabelling of the fixed points. -/
theorem gaze_swap {l' : Type} [Fintype l'] {q : Fin 2 ⊕ l → Label} {q' : Fin 2 ⊕ l' → Label} (e : l' ≃ l)
    (hq : (∀ j, q' j = q (Equiv.sumCongr (Equiv.swap 0 1) e j)) ∨
      ∀ j, q' j = (q (Equiv.sumCongr (Equiv.swap 0 1) e j)).flip) :
    gaze ν U v ![b,a] q' (Z ∘ e) = gaze ν U v ![a,b] q Z := by
  let E := Equiv.sumCongr (Equiv.swap (0 : Fin 2) 1) e
  let s := MeasurableEquiv.piCongrLeft (fun _ : Fin 2 => Point 2) (Equiv.swap 0 1)
  have hp := volume_measurePreserving_piCongrLeft (fun _ : Fin 2 => Point 2) (Equiv.swap 0 1)
  have hs (X : Fin 2 → Point 2) (j : Fin 2) : s X j = X (Equiv.swap 0 1 j) := by
    have := Equiv.piCongrLeft_apply_apply (fun _ : Fin 2 => Point 2) (Equiv.swap 0 1) X (Equiv.swap 0 1 j)
    rwa [Equiv.swap_apply_self] at this
  rw [gaze,gaze,← hp.integral_comp' (g := fun X => weighted ν (U:Filter ι) v ![b,a] q' (Sum.elim X (Z ∘ e)))]
  refine integral_congr_ae (.of_forall fun X => ?_)
  change weighted ν (U:Filter ι) v ![b,a] q' (Sum.elim (s X) (Z ∘ e)) = _
  have h₁ : (Sum.elim (s X) (Z ∘ e)) = (Sum.elim X Z) ∘ E := by
    funext j; rcases j with j | j
    · exact hs X j
    · rfl
  have h₂ : value ν (U:Filter ι) v q' ((Sum.elim X Z) ∘ E) = value ν (U:Filter ι) v q (Sum.elim X Z) := by
    rcases hq with hq | hq
    · rw [show q' = q ∘ E from funext hq,value_relabel]
    · rw [show q' = fun j => ((q ∘ E) j).flip from funext hq,value_flip,value_relabel]
  have h₃ : s X 0 = X 1 := by rw [hs,Equiv.swap_apply_left]
  have h₄ : s X 1 = X 0 := by rw [hs,Equiv.swap_apply_right]
  simp only [weighted,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,Sum.elim_inl,h₃,h₄]
  rw [h₁,h₂]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
