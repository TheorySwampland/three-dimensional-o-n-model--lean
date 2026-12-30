module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Relocate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Joint.Motion

/-! Strong continuity of translations on the full magnetic record follows by changing the coupling. -/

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

open Recovery.Plane.Embedding (pull relocate)
open Heated.Exterior.Joint (continuous_transport)

variable (hS : IsRawField S) (hQ : Q ∈ family S)

def translate (hS : IsRawField S) (hQ : Q ∈ family S) (x : Point 2) :
    Lp ℂ 2 Q.toMeasure →ₗᵢ[ℂ] Lp ℂ 2 Q.toMeasure :=
  pull (Surface.stationary hS hQ x)

theorem translate_ae (x : Point 2) (u : Lp ℂ 2 Q.toMeasure) :
    ⇑(translate hS hQ x u) =ᵐ[Q.toMeasure] u ∘ move x :=
  Lp.coeFn_compMeasurePreserving _ _

theorem translate_zero (u : Lp ℂ 2 Q.toMeasure) : translate hS hQ 0 u = u := by
  apply Lp.ext
  refine (translate_ae hS hQ 0 u).trans (.of_forall fun w => ?_)
  simp [move_zero]

theorem translate_add (x y : Point 2) (u : Lp ℂ 2 Q.toMeasure) :
    translate hS hQ x (translate hS hQ y u) = translate hS hQ (x+y) u := by
  apply Lp.ext
  refine (translate_ae hS hQ x _).trans
    (((Surface.stationary hS hQ x).quasiMeasurePreserving.ae_eq_comp
      (translate_ae hS hQ y u)).trans ?_)
  refine EventuallyEq.trans (.of_forall fun w => ?_) (translate_ae hS hQ (x+y) u).symm
  simp only [Function.comp_apply,move_add,add_comm y x]

include hS hQ in
private theorem realize {v : ℕ → Point 2} {x : Point 2} (hv : Tendsto v atTop (𝓝 x)) :
    Recovery.Plane.Realization Q.toMeasure Q.toMeasure Q (fun n => move (v n)) (move x)
      (fun _ => id) := by
  refine ⟨fun n => Surface.stationary hS hQ (v n),Surface.stationary hS hQ x,
    fun _ => measurable_id,fun f => ?_⟩
  refine tendstoInMeasure_of_tendsto_ae (fun n =>
    ((continuous_eval_const f).measurable.comp (measurable_move (v n))).aestronglyMeasurable)
      (.of_forall fun w => ?_)
  exact ((continuous_eval_const f).tendsto _).comp
    ((continuous_transport.tendsto _).comp (hv.prodMk_nhds tendsto_const_nhds))

theorem continuous_translate (u : Lp ℂ 2 Q.toMeasure) :
    Continuous (fun x => translate hS hQ x u) := by
  refine continuous_iff_seqContinuous.mpr fun v x hv => ?_
  let r := realize hS hQ (show Tendsto (fun _ : ℕ => x) atTop (𝓝 x) from tendsto_const_nhds)
  exact relocate r (realize hS hQ hv) (u := fun _ => u) (x := u) tendsto_const_nhds

abbrev forward (hS : IsRawField S) (hQ : Q ∈ family S) (s : ℝ) :=
  translate hS hQ (Pi.single 0 s)

theorem forward_ae (s : ℝ) (u : Lp ℂ 2 Q.toMeasure) :
    ⇑(forward hS hQ s u) =ᵐ[Q.toMeasure] u ∘ move (Pi.single 0 s) :=
  translate_ae hS hQ _ u

theorem forward_zero (u : Lp ℂ 2 Q.toMeasure) : forward hS hQ 0 u = u := by
  rw [forward,Pi.single_zero,translate_zero]

theorem continuous_forward (u : Lp ℂ 2 Q.toMeasure) :
    Continuous (fun s => forward hS hQ s u) := by
  have hs : Continuous (fun s : ℝ => (Pi.single 0 s : Point 2)) := by
    refine continuous_pi fun i => ?_
    by_cases hi : i = 0
    · simp [hi]
      exact continuous_id
    simp [hi]
    exact continuous_const
  exact (continuous_translate hS hQ u).comp hs

theorem forward_add (s t : ℝ) (u : Lp ℂ 2 Q.toMeasure) :
    forward hS hQ s (forward hS hQ t u) = forward hS hQ (s+t) u := by
  rw [forward,forward,forward,translate_add,Pi.single_add]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier
end
