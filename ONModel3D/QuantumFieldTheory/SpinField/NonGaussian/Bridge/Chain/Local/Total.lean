module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Point

/-! The limit readings satisfy the laws of the abstract field: linearity and symmetry in the leg windows, invariance under translations, continuity, and the forms of plain legs and of one mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
open Harmonic.Pair (profile)
open Harmonic.Limit (value)
open scoped Topology ENNReal
variable {ι : Type} {U : Ultrafilter ι} {v : ι → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t : ℝ}
  {a b ψ : Point 2 → ℝ} {x y z : Point 2}

theorem swap_two (x y : Point 2) : ![x,y] ∘ (Equiv.swap (0 : Fin 2) 1) = ![y,x] := by
  funext j; fin_cases j <;> rfl

theorem gaze_cross_comm (a b : Point 2 → ℝ) (x y : Point 2) :
    gaze ν U v ![b,a] crossLabels ![y,x] = gaze ν U v ![a,b] crossLabels ![x,y] := by
  have := gaze_swap (ν := ν) (U := U) (v := v) (a := a) (b := b) (Z := ![x,y]) (q := crossLabels) (q' := crossLabels)
    (Equiv.swap (0 : Fin 2) 1) (.inr fun j => by rcases j with j | j <;> fin_cases j <;> rfl)
  rwa [swap_two] at this

/-- The profile of two opposite charges is even. -/
theorem profile_even (h : Harmonic.Limit.Joint ν η U v) (m : Harmonic.Pair.Mode) (x : Point 2) :
    profile ν (U:Filter ι) v m (-x) = profile ν (U:Filter ι) v m x := by
  by_cases hx : x = 0
  · rw [hx,neg_zero]
  let q : Unit ⊕ Unit → Harmonic.Label := Sum.elim (fun _ => Harmonic.Pair.labels m 0) fun _ => Harmonic.Pair.labels m 1
  have h₁ := pair_word h m (Y := 0) (X := x) (Ne.symm hx) (q := q) rfl
  have h₂ := pair_word h m (Y := x) (X := 0) hx (q := q) rfl
  rw [zero_sub] at h₁
  rw [sub_zero] at h₂
  rw [← h₁,← h₂,← value_flip,← value_relabel (Equiv.sumComm Unit Unit)]
  congr 1
  · funext j
    rcases j with j | j <;> cases m <;> rfl
  · funext j
    rcases j with j | j <;> rfl

theorem profile_turn (W : World ν η U v) (m : Harmonic.Pair.Mode) {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q.transpose*Q = 1)
    (x : Point 2) : profile ν (U:Filter ι) v m (Q.mulVec x) = profile ν (U:Filter ι) v m x := by
  by_cases hx : x = 0
  · rw [hx,Matrix.mulVec_zero]
  have hQx : Q.mulVec x ≠ 0 := fun h => hx (by
    rw [← Matrix.one_mulVec x,← hQ,← Matrix.mulVec_mulVec,h,Matrix.mulVec_zero])
  let q : Unit ⊕ Unit → Harmonic.Label := Sum.elim (fun _ => Harmonic.Pair.labels m 0) fun _ => Harmonic.Pair.labels m 1
  have h₁ := pair_word W.joint m (Y := Q.mulVec x) (X := 0) hQx (q := q) rfl
  have h₂ := pair_word W.joint m (Y := x) (X := 0) hx (q := q) rfl
  rw [sub_zero] at h₁ h₂
  rw [← h₁,← h₂]
  have hi : Function.Injective (Sum.elim (fun _ => x) fun _ => 0 : Unit ⊕ Unit → Point 2) := by
    rintro (i | i) (j | j) h
    · rfl
    · exact absurd h hx
    · exact absurd h.symm hx
    · rfl
  rw [← value_turn W.joint W.pos W.small q hi hQ]
  congr 1
  funext j
  rcases j with j | j
  · rfl
  · exact (Matrix.mulVec_zero Q).symm

theorem pairing_comm (h : Harmonic.Limit.Joint ν η U v) (a b : Point 2 → ℝ) :
    pairing ν (U:Filter ι) v b a = pairing ν (U:Filter ι) v a b := by
  let s := MeasurableEquiv.piCongrLeft (fun _ : Fin 2 => Point 2) (Equiv.swap 0 1)
  have hp := volume_measurePreserving_piCongrLeft (fun _ : Fin 2 => Point 2) (Equiv.swap 0 1)
  have hs (X : Fin 2 → Point 2) (j : Fin 2) : s X j = X (Equiv.swap 0 1 j) := by
    have := Equiv.piCongrLeft_apply_apply (fun _ : Fin 2 => Point 2) (Equiv.swap 0 1) X (Equiv.swap 0 1 j)
    rwa [Equiv.swap_apply_self] at this
  rw [pairing,pairing,← hp.integral_comp' (g := fun X => b (X 0)*a (X 1)*profile ν (U:Filter ι) v .magnetic (X 0-X 1))]
  refine integral_congr_ae (.of_forall fun X => ?_)
  change b (s X 0)*a (s X 1)*profile ν (U:Filter ι) v .magnetic (s X 0-s X 1) = _
  rw [hs,hs,Equiv.swap_apply_left,Equiv.swap_apply_right,← neg_sub (X 0) (X 1),profile_even h .magnetic]
  ring

theorem pairing_move (d : Point 2) (a b : Point 2 → ℝ) :
    pairing ν (U:Filter ι) v (move d a) (move d b) = pairing ν (U:Filter ι) v a b := by
  rw [pairing,pairing,← integral_add_right_eq_self _ (fun _ => d : Fin 2 → Point 2)]
  refine integral_congr_ae (.of_forall fun X => ?_)
  simp only [move,Pi.add_apply,add_sub_cancel_right,add_sub_add_right_eq_sub]

theorem pairing_turn (W : World ν η U v) {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q.transpose*Q = 1) (a b : Point 2 → ℝ) :
    pairing ν (U:Filter ι) v (fun x => a (Q.mulVec x)) (fun x => b (Q.mulVec x)) = pairing ν (U:Filter ι) v a b := by
  let e := ConstructiveQFT.Model.Ising3D.ScalingLimit.rotationPointEquiv Q hQ
  have hp := volume_preserving_pi (fun _ : Fin 2 => Harmonic.Magnetic.preserving hQ)
  let E : (Fin 2 → Point 2) ≃ₜ (Fin 2 → Point 2) := Homeomorph.piCongrRight fun _ => e.toHomeomorph
  rw [pairing,pairing,← hp.integral_comp E.measurableEmbedding fun X : Fin 2 → Point 2 =>
    a (X 0)*b (X 1)*profile ν (U:Filter ι) v .magnetic (X 0-X 1)]
  refine integral_congr_ae (.of_forall fun X => ?_)
  change _ = a (Q.mulVec (X 0))*b (Q.mulVec (X 1))*profile ν (U:Filter ι) v .magnetic (Q.mulVec (X 0)-Q.mulVec (X 1))
  rw [← Matrix.mulVec_sub,profile_turn W .magnetic hQ]

theorem cross_comm (h : Harmonic.Limit.Joint ν η U v) (a b : Point 2 → ℝ) (x y : Point 2) :
    crossValue ν U v b a y x = crossValue ν U v a b x y := by
  rw [crossValue,crossValue,gaze_cross_comm,pairing_comm h,← neg_sub y x]
  rw [ringValue,profile_even h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
