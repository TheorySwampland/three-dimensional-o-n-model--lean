module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Present

/-! Inner products of heated words put the first list in negative time
and the second in positive time. The two readings use the same field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift

open Critical MeasureTheory
open Equator.Rigid.Special.Axis
open Selection.Letter.Packet.Field.Annulus (move move_add move_zero moveEquiv)
open scoped InnerProductSpace ComplexConjugate

variable {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : Probe.Traces hm} {C : ℂ → H →L[ℂ] H} {Ω : H} {B : Cut → H →L[ℂ] H}

variable {S : LatticeFamily} (hS : IsRawField S) (hQ : Q ∈ family S)

include hS hQ in
private theorem integral_move (f : Field 2 → ℝ) (s : ℝ) :
    (∫ w, f (move (Pi.single 0 s) w) ∂Q.toMeasure) = ∫ w, f w ∂Q.toMeasure :=
  (stationary hS hQ (Pi.single 0 s)).integral_comp
    (moveEquiv (Pi.single 0 s)).measurableEmbedding f

private theorem transfer {A : H →L[ℂ] H} (ha : IsSelfAdjoint A) (x y : H) :
    ⟪A x,y⟫_ℂ = ⟪x,A y⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,ha.star_eq]

variable (h : Wick T C Ω B)

include hS hQ h

theorem Wick.pair {l : Steps} (hl : Positive l) {x : H} {f : Field 2 → ℝ}
    (hx : Presented T C Ω B x f) :
    ⟪act C B l Ω,x⟫_ℂ = ((∫ w, observeNeg T l 0 w * f w ∂Q.toMeasure : ℝ) : ℂ) := by
  induction l generalizing x f with
  | nil =>
    obtain ⟨r,hr,ha,ho⟩ := hx 1 one_pos
    have hv : C (((1:ℝ):ℂ)*Complex.I) Ω = Ω := h.clock.fixed (by simp)
    have he := h.expect r hr
    rw [ha,← transfer (heat_self h.clock zero_le_one),hv] at he
    simp only [ho,integral_move hS hQ] at he
    simpa only [act,one_apply_eq_self,observeNeg,one_mul] using he
  | cons z l ih =>
    obtain ⟨s,b⟩ := z
    obtain ⟨hs,hl⟩ := positive_cons.mp hl
    rw [act,mul_apply_eq_comp,mul_apply_eq_comp,transfer (heat_self h.clock hs.le),
      transfer (h.self b),ih hl (hx.insert b hs)]
    congr 1
    rw [← integral_move hS hQ (fun w => observeNeg T l 0 w *
      ((T.observation b.letter b.pos).value w * f (move (Pi.single 0 s) w))) (-s)]
    apply integral_congr_ae
    refine .of_forall fun w => ?_
    dsimp only
    rw [observeNeg,observeNeg_move,move_add,← Pi.single_add,add_neg_cancel,
      Pi.single_zero,move_zero,zero_sub,zero_add]
    ac_rfl

theorem Wick.gram {l r : Steps} {t : ℝ} (hl : Positive l) (hr : Positive r) (ht : 0 ≤ t) :
    ⟪act C B l Ω,C ((t:ℂ)*Complex.I) (act C B r Ω)⟫_ℂ =
      ((∫ w, observeNeg T l 0 w * observe T r t w ∂Q.toMeasure : ℝ) : ℂ) := by
  have hx := (present h.clock T B hr).heat h.clock ht
  simpa only [observe_move,zero_add] using Wick.pair hS hQ h hl hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift
end
