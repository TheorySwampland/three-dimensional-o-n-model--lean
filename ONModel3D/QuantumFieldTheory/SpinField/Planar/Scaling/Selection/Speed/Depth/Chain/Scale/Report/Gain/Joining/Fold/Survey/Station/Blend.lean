module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Station.Test

/-! Sample two local fine records independently from a common coarse record. Locality on the next layer follows from the two sampling kernels. -/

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

def blend (R R' : Kernel (Trace.Pattern C V) (Trace.Pattern F V)) (G : Probe F A V) :
    Probe C A V :=
  fun y' y z => apply R' y fun x => apply R y' fun u => G u x z

omit [Fintype C] [Fintype A] in
theorem blend_bound (hR : Local I' R.mass) (hR' : Local O' R'.mass)
    {G : Probe F A V} (hG : Bounded I O G) : Bounded I' O' (blend R R' G) := by
  constructor
  · intro y z a b h
    simp only [blend,apply]
    rw [hR a b h]
  · intro y z a b h
    simp only [blend,apply]
    rw [hR' a b h]
  intro a y z
  exact apply_bound R' y fun x => apply_bound R a fun u => hG.unit u x z

omit [Fintype A] in
theorem bind_local (h : Local I L.mass) (R : Kernel (Trace.Pattern C V) (Trace.Pattern F V)) :
    Local I (bind L R).mass := by
  intro a b he
  simp only [bind,h a b he]

omit [Fintype F] in
theorem composite (K : F → Law C) (Q : C → Law A) (x : Trace.Pattern F V)
    (f : Trace.Pattern A V → ℝ) :
    (batch (fun u => (K u).bind Q) x).mean f =
      (batch K x).mean (fun y => (batch Q y).mean f) := by
  rw [← Law.bind_mean]
  exact congrArg (fun p : Law (Trace.Pattern A V) => p.mean f)
    (Law.array_bind (fun i : ↥V => K (x i)) (fun _ => Q)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Prediction
end
