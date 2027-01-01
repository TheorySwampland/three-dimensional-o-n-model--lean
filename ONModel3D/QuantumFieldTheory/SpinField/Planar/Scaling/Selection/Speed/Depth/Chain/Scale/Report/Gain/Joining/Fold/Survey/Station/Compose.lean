module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Station.Joint
import Mathlib.Tactic.Ring

/-! Combine adjacent predictions through separated intermediate records. Releasing the outer draw costs one further application of its original error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Prediction

open Finset Reference
open Trace (Local)
open Radial.Magnetic.Word.Random (Kernel)
open UniqueCFT.Report (Law)
open Carrier.Balance (batch)
open scoped Classical

variable {F C A : Type} [Fintype F] [Fintype C] [Fintype A]
    {V I O I' O' : Finset Site} {E E' : ℝ}
    {p : Law (Trace.Pattern F V)} {K : F → Law C} {Q : C → Law A}
    {R R' : Kernel (Trace.Pattern C V) (Trace.Pattern F V)}
    {L : Kernel (Trace.Pattern A V) (Trace.Pattern C V)}

variable {G : Probe F A V}

theorem to_blend (hR' : Accurate p K R' O ∅ E) (Q : C → Law A)
    (R : Kernel (Trace.Pattern C V) (Trace.Pattern F V)) (hG : Bounded I O G) :
    |live p K Q (fun x y z => apply R y fun u => G u x z) -
      sample (p.bind (batch K)) Q (blend R R' G)| ≤ E := by
  refine restore hR' Q (fun x y z => apply R y fun u => G u x z) ?_ ?_
  · intro y z x x' hx
    exact congrArg (apply R y) (funext fun u => hG.outer u z x x' hx)
  exact fun _ _ _ => apply_bound _ _ fun _ => hG.unit ..

theorem to_final (hR' : Accurate p K R' O ∅ E) (Q : C → Law A)
    (L : Kernel (Trace.Pattern A V) (Trace.Pattern C V))
    (R : Kernel (Trace.Pattern C V) (Trace.Pattern F V)) (hG : Bounded I O G) :
    |replace (p.bind (batch K)) Q L (blend R R' G) -
      replace p (fun u => (K u).bind Q) (bind L R) G| ≤ E := by
  let g : Triple F C A V := fun x _ z => apply (bind L R) z fun u => G u x z
  have h₁ : replace p (fun u => (K u).bind Q) (bind L R) G = live p K Q g :=
    congrArg p.mean (funext fun x => composite K Q x
      (fun z => apply (bind L R) z fun u => G u x z))
  have h₂ : replace (p.bind (batch K)) Q L (blend R R' G) = restored p K Q R' g := by
    refine congrArg (p.bind (batch K)).mean (funext fun y => congrArg (batch Q y).mean
      (funext fun z => ?_))
    exact (apply_comm L z R' y (fun v x => apply R v fun u => G u x z)).trans
      (congrArg (apply R' y) (funext fun x => (apply_bind L R z (fun u => G u x z)).symm))
  rw [h₁,h₂,abs_sub_comm]
  refine restore hR' Q g ?_ ?_
  · intro _ z x x' hx
    exact congrArg (apply (bind L R) z) (funext fun u => hG.outer u z x x' hx)
  exact fun _ _ _ => apply_bound _ _ fun _ => hG.unit ..

theorem compose (hR : Accurate p K R I O E) (hR' : Accurate p K R' O ∅ E)
    (hl : Local I' R.mass) (hl' : Local O' R'.mass)
    (hL : Accurate (p.bind (batch K)) Q L I' O' E') :
    Accurate p (fun u => (K u).bind Q) (bind L R) I O (3*E+E') := by
  intro G hG
  have h₁ := expose hR Q hG
  have h₂ := to_blend hR' Q R hG
  have h₃ := hL _ (blend_bound hl hl' hG)
  have h₄ := to_final hR' Q L R hG
  have h₅ := (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)
  have h₆ := (abs_sub_le _ _ _).trans (add_le_add h₃ h₄)
  exact ((abs_sub_le _ _ _).trans (add_le_add h₅ h₆)).trans_eq (by ring)

theorem weaken (h : Accurate p K R I O E) (hE : E ≤ E') : Accurate p K R I O E' :=
  fun G hG => (h G hG).trans hE

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Prediction
end
