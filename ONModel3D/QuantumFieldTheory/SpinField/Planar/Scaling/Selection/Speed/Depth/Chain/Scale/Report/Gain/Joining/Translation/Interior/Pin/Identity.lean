module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Pin.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial.Combine
import Mathlib.Tactic.Ring

/-! Express a cylinder comparison as a finite sum of normalized errors for pinned assignments, with all interior prices restored. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Pin

open MeasureTheory Filter Finset Reference
open Reflect.Readout (Reads)
open scoped Classical Topology
open Metric Real
open Reversal.Monomial (touch conditioned)
open Reversal.Normalize (total total_regular numerator)
open Translation.Attach (sheet)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {M V : Finset Site} (T : Tilt A) {f : Test A} {s K δ : ℝ}
    (G : ℂ → Finset Site → ℂ)
    (L : (↥M → A) → ℂ → Finset Site → ℂ)

set_option maxHeartbeats 700000

open Reversal.Monomial (combine split_numerator)

def estimate (f : Test A) (z : ℂ) :=
  total T.zone (combine T M f L) z / total T.zone G z

theorem actual (hM : M ⊆ T.zone) (hf : Reads M f) :
    T.mean ∅ f = fun z => numerator T f z / T.partition z := by
  have hv : Reads T.zone f :=
    ⟨fun _ _ h => hf.support (fun i hi => h i (hM hi)),hf.pos,hf.unit⟩
  exact funext fun z => Attach.observe_eq T z hv

theorem identity (hM : M ⊆ T.zone) (hf : Reads M f) :
    T.mean ∅ f - estimate T G L f =
      ∑ p : ↥M → A, fun z => (f (Translation.complete M p):ℂ) * gap T G L p z := by
  funext z
  simp only [Pi.sub_apply,actual T hM hf,estimate,split_numerator T hM hf,Finset.sum_apply]
  simp only [total,combine]
  rw [sum_comm,sum_div,sum_div,← sum_sub_distrib]
  refine sum_congr rfl (fun p _ => ?_)
  rw [← mul_sum,gap]
  simp only [total]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Pin
end
