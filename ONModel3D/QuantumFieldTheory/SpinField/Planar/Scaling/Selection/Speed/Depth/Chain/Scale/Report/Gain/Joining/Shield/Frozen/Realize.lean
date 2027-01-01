module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frozen.Pad

/-! A bounded separately measured test is a continuous multilinear map in the finite enumeration of its actual support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen

open Finset Network Network.Flow Acceleration
open Support (Space Fiber)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Function (update)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r : ℝ}
    {X Z : Finset Site} {D V T : Finset (Finset Site)}

variable {f : Row F u r → ℝ}

def Test.map (hf : Test D f) (e : Fin D.card ≃ ↥D) :
    MultilinearMap (RingHom.id ℝ) (fun i => Space F u r (e i).val) ℝ where
  toFun v := f (pad e v)
  map_update_add' v i x y := by
    obtain ⟨P,hP⟩ := hf.pad_tested e v i
    refine (hP (x+y)).trans ?_
    rw [map_add,_root_.add_apply,← hP x,← hP y]
  map_update_smul' v i c x := by
    obtain ⟨P,hP⟩ := hf.pad_tested e v i
    refine (hP (c • x)).trans ?_
    rw [map_smul,_root_.smul_apply,← hP x,RingHom.id_apply]

theorem Test.realize (hf : Test D f) {C : ℝ}
    (hb : ∀ x, ‖f x‖ ≤ C * ∏ X ∈ D, ‖x X‖) : Realized D f := by
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe D)).symm
  let A := hf.map e
  have hA (v) : ‖A v‖ ≤ C * ∏ i, ‖v i‖ :=
    (hb _).trans_eq (congrArg (C * ·) (pad_prod e v))
  exact ⟨e,A.mkContinuous C hA,hf.pad_tested e,hf.pad_agree e⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen
end
