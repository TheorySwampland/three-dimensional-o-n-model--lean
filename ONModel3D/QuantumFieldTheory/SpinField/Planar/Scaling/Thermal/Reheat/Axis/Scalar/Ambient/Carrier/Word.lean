module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier.Translate

/-! Represent bounded ordered magnetic words on the common Euclidean probability space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier

open Critical Filter MeasureTheory QFTInfra.Foundation
open Selection.Letter.Packet.Field.Plane (zeroMirror zeroMirror_component zeroRecord_le)
open Selection.Letter.Packet.Field.Annulus (move move_add move_zero measurable_move)
open Equator.Rigid.Special.Axis
open Equator.Rigid.Special.Axis.Margin (slabTime slabTest)
open Reheat.Axis.Surface.Lift (Cut Steps Wick Positive act observe observeNeg)
open scoped Topology ContDiff InnerProductSpace

variable {S : LatticeFamily} {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}

open Equator.Rigid.Special.Axis.Probe (Traces)
open Reheat.Axis.Surface.Lift (observe_move)
open Recovery.Plane (vacuum vacuum_ae)

variable (hS : IsRawField S) (hQ : Q ∈ family S) (T : Traces hm)

def cut (T : Traces hm) (k : Cut) := (T.observation k.letter k.pos).ambientMul

theorem cut_ae (k : Cut) (x : Lp ℂ 2 Q.toMeasure) : ⇑(cut T k x) =ᵐ[Q.toMeasure]
    fun w => ((T.observation k.letter k.pos).value w : ℂ) * x w :=
  (T.observation k.letter k.pos).ambientMul_apply x

def word (hS : IsRawField S) (hQ : Q ∈ family S) (T : Traces hm) :
    Steps → Lp ℂ 2 Q.toMeasure
  | [] => (vacuum Q).val
  | (s,k)::l => forward hS hQ s (cut T k (word hS hQ T l))

theorem word_ae (l : Steps) :
    ⇑(word hS hQ T l) =ᵐ[Q.toMeasure] fun w => (observe T l 0 w : ℂ) := by
  induction l with
  | nil =>
    rw [word]
    simpa only [observe,Complex.ofReal_one] using vacuum_ae Q
  | cons z l ih =>
    obtain ⟨s,k⟩ := z
    have hp := (Surface.stationary hS hQ (Pi.single 0 s)).quasiMeasurePreserving
    rw [word]
    filter_upwards [forward_ae hS hQ s (cut T k (word hS hQ T l)),
      hp.ae_eq_comp (cut_ae T k (word hS hQ T l)),hp.ae_eq_comp ih] with w h₁ h₂ h₃
    rw [h₁,h₂]
    simp only [Function.comp_apply] at h₃ ⊢
    rw [h₃,observe_move,observe,zero_add,Complex.ofReal_mul]

theorem shifted_word_ae (s : ℝ) (l : Steps) :
    ⇑(forward hS hQ s (word hS hQ T l)) =ᵐ[Q.toMeasure] fun w => (observe T l s w : ℂ) := by
  refine (forward_ae hS hQ s _).trans
    (((Surface.stationary hS hQ (Pi.single 0 s)).quasiMeasurePreserving.ae_eq_comp
      (word_ae hS hQ T l)).trans (.of_forall fun w => ?_))
  simp only [Function.comp_apply,observe_move,zero_add]

theorem shifted_vacuum (s : ℝ) : forward hS hQ s (vacuum Q).val = (vacuum Q).val := by
  apply Lp.ext
  refine (forward_ae hS hQ s _).trans
    (((Surface.stationary hS hQ (Pi.single 0 s)).quasiMeasurePreserving.ae_eq_comp
      (vacuum_ae Q)).trans (vacuum_ae Q).symm)

theorem shifted_word {l : Steps} (hl : Surface.Lift.Positive l) {s : ℝ} (hs : 0 ≤ s) :
    ∃ l' : Steps, Surface.Lift.Positive l' ∧ word hS hQ T l' = forward hS hQ s (word hS hQ T l) ∧
      ∀ w, observe T l' 0 w = observe T l s w := by
  cases l with
  | nil => exact ⟨[],hl,(shifted_vacuum hS hQ s).symm,fun _ => rfl⟩
  | cons z l =>
    obtain ⟨t,k⟩ := z
    obtain ⟨ht,hl⟩ := Surface.Lift.positive_cons.mp hl
    refine ⟨(s+t,k)::l,Surface.Lift.positive_cons.mpr ⟨add_pos_of_nonneg_of_pos hs ht,hl⟩,?_,?_⟩
    · rw [word,word,forward_add]
    intro w
    rw [observe,observe,zero_add]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier
end
