module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Shrink.Point

/-! Extend point identities in exactly the pending variables. The coordinates already visited may have arbitrary values. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice

open Finset Network Network.Flow
open Letter.Period.Magnetic.Initial (Tested)
open Translation.Reversal.Monomial (frozen_on)
open Acceleration.Support (point unit Space Fiber)
open scoped Classical

variable {κ : Type} {F : Frame κ} {v r : ℝ} {V : Finset Site}

theorem subset_ext {P Q : (∀ i : ↥V, Space F v r {i.val}) → ℝ} (χ : Wide) (l : List ↥V)
    (hp : ∀ U i, i ∈ l → Tested (fun z => P (Function.update U i z)))
    (hq : ∀ U i, i ∈ l → Tested (fun z => Q (Function.update U i z)))
    (he : ∀ U U' : (∀ i : ↥V, Space F v r {i.val}), (∀ i ∈ l, U i = U' i) → P U = P U' ∧ Q U = Q U')
    (hz : ∀ y : ∀ i : ↥V, Fiber F v r {i.val},
      P (fun i => point χ (y i)) = Q (fun i => point χ (y i)))
    (U : (∀ i : ↥V, Space F v r {i.val})) : P U = Q U := by
  let a := fun i : ↥V => unit F v r {i.val}
  let U' : (∀ i : ↥V, Space F v r {i.val}) := fun i => if i ∈ l then U i else point χ (a i)
  obtain ⟨hP,hQ⟩ := he U U' (fun _ h => (ite_eq_left h).symm)
  rw [hP,hQ]
  refine frozen_on χ l.toFinset (fun w i hi => hp w i (List.mem_toFinset.mp hi))
    (fun w i hi => hq w i (List.mem_toFinset.mp hi)) a (fun y _ => hz y) U' ?_
  exact fun _ h => ite_eq_right (mt List.mem_toFinset.mpr h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
