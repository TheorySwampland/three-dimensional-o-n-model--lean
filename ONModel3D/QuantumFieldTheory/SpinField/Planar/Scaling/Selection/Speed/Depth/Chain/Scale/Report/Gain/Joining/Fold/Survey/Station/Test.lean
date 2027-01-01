module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Station.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Transit

/-! Two separated private probes may depend jointly on the complete coarse report. Only the first probe is resampled. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Prediction

open Finset Reference
open Radial.Magnetic.Word.Random (Kernel)
open UniqueCFT.Report (Law)
open Trace (Local)
open Carrier.Balance (batch)
open scoped Classical

variable {F C : Type} {V I O : Finset Site}

abbrev Probe (F C : Type) (V : Finset Site) :=
  Trace.Pattern F V → Trace.Pattern F V → Trace.Pattern C V → ℝ

structure Bounded (I O : Finset Site) (G : Probe F C V) : Prop where
  inner : ∀ x y, Local I (fun z => G z x y)
  outer : ∀ z y, Local O (fun x => G z x y)
  unit : ∀ z x y, |G z x y| ≤ 1

variable [Fintype F] [Fintype C]

def sample (p : Law (Trace.Pattern F V)) (K : F → Law C) (G : Probe F C V) :=
  p.mean fun x => (batch K x).mean fun y => G x x y

def replace (p : Law (Trace.Pattern F V)) (K : F → Law C) (R : Kernel (Trace.Pattern C V) (Trace.Pattern F V))
    (G : Probe F C V) :=
  p.mean fun x => (batch K x).mean fun y => apply R y (fun z => G z x y)

def Accurate (p : Law (Trace.Pattern F V)) (K : F → Law C)
    (R : Kernel (Trace.Pattern C V) (Trace.Pattern F V)) (I O : Finset Site) (E : ℝ) : Prop :=
  ∀ G : Probe F C V, Bounded I O G → |sample p K G - replace p K R G| ≤ E

theorem empty (p : Law (Trace.Pattern F V)) (K : F → Law C) (x₀ : Trace.Pattern F V) (O : Finset Site) :
    Accurate p K (point x₀) ∅ O 0 := by
  intro G hG
  have he (x y) : G x x y = G x₀ x y := hG.inner x y x x₀ (by simp)
  simp only [sample,replace,apply_point,he,sub_self,abs_zero,le_refl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Prediction
end
