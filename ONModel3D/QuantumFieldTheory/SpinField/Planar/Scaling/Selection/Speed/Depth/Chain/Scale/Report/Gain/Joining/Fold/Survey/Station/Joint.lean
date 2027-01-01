module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Station.Blend

/-! Pass a local prediction through an arbitrary further positive channel. The outer fine record may be restored with the same one-layer error. -/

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

abbrev Triple (F C A : Type) (V : Finset Site) :=
  Trace.Pattern F V → Trace.Pattern C V → Trace.Pattern A V → ℝ

def live (p : Law (Trace.Pattern F V)) (K : F → Law C) (Q : C → Law A) (g : Triple F C A V) :=
  p.mean fun x => (batch K x).mean fun y => (batch Q y).mean (g x y)

def restored (p : Law (Trace.Pattern F V)) (K : F → Law C) (Q : C → Law A)
    (R' : Kernel (Trace.Pattern C V) (Trace.Pattern F V)) (g : Triple F C A V) :=
  (p.bind (batch K)).mean fun y => (batch Q y).mean fun z => apply R' y fun x => g x y z

theorem restore (hR' : Accurate p K R' O ∅ E) (Q : C → Law A)
    (g : Triple F C A V) (hl : ∀ y z, Local O (fun x => g x y z))
    (hu : ∀ x y z, |g x y z| ≤ 1) :
    |live p K Q g - restored p K Q R' g| ≤ E := by
  let H : Probe F C V := fun x _ y => (batch Q y).mean (g x y)
  have hb : Bounded O ∅ H := by
    constructor
    · intro _ y x x' hx
      exact congrArg (batch Q y).mean (funext fun z => hl y z x x' hx)
    · exact fun _ _ _ _ _ => rfl
    exact fun _ _ _ => mean_bound _ fun _ => hu ..
  have he : replace p K R' H = restored p K Q R' g := by
    rw [restored,Law.bind_mean]
    exact congrArg p.mean (funext fun x => congrArg (batch K x).mean
      (funext fun y => apply_mean R' y (batch Q y) (fun u => g u y)))
  rw [← he]
  exact hR' H hb

theorem expose (hR : Accurate p K R I O E) (Q : C → Law A)
    {G : Probe F A V} (hG : Bounded I O G) :
    |sample p (fun u => (K u).bind Q) G -
      live p K Q (fun x y z => apply R y fun u => G u x z)| ≤ E := by
  let H : Probe F C V := fun u x y => (batch Q y).mean (G u x)
  have hb : Bounded I O H := by
    constructor
    · intro x y u u' hu
      exact congrArg (batch Q y).mean (funext fun z => hG.inner x z u u' hu)
    · intro u y x x' hx
      exact congrArg (batch Q y).mean (funext fun z => hG.outer u z x x' hx)
    exact fun _ _ _ => mean_bound _ fun _ => hG.unit ..
  have h₁ : sample p (fun u => (K u).bind Q) G = sample p K H :=
    congrArg p.mean (funext fun x => composite K Q x (G x x))
  have h₂ : replace p K R H = live p K Q (fun x y z => apply R y fun u => G u x z) :=
    congrArg p.mean (funext fun x => congrArg (batch K x).mean
      (funext fun y => apply_mean R y (batch Q y) (fun u => G u x)))
  rw [h₁,← h₂]
  exact hR H hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Prediction
end
