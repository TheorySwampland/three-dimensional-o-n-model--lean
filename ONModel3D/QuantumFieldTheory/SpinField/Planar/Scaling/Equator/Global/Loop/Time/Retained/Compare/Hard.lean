module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Leakage.Improvement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Edge.Lower.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Smooth

/-! Control the smoothed discard at fixed secant length by the full arm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Retained.Compare

open MeasureTheory Set Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open Time.Solo Probe.Straight

variable {S : Finset Sweep.Site → ℝ} {M α p ε d v C t : ℝ}

theorem weighted_arm (hs : StripEntropy S M) (ha : 0 < α) (hv : 0 < v)
    (h : Weighted α (straightLog S) t) : Weighted α (arm S v) t := by
  refine weighted_between ha (Edge.measurable_arm hs hv) (weighted_const ha 0 t) h ?_
    (fun u => (Edge.arm_bounds hs hv u).2)
  intro u
  rw [neg_zero]
  exact (Edge.arm_bounds hs hv u).1

theorem measurable_loss (hs : StripEntropy S M) (hv : 0 < v) (hd : 0 < d) :
    Measurable (loss S d v) := by
  have hm := secant_measurable hs (Probe.Front.mask_valid hd.le).complement
    (fun _ _ _ => by rw [Inner.angleMask_add]) hv
  exact hm

theorem hard (hs : StripEntropy S M) (ha : 0 < α) (hv : 0 < v) (hd : 0 < d)
    (h : Weighted α (straightLog S) t) :
    Weighted α (loss S d v) t ∧ smooth α (loss S d v) t ≤ smooth α (arm S v) t := by
  have hw := weighted_arm hs ha hv h
  have hl : Weighted α (loss S d v) t := by
    refine weighted_between ha (measurable_loss hs hv hd) (weighted_const ha 0 t) hw ?_
      (Leakage.loss_le_arm hs hd.le hv)
    intro u
    rw [neg_zero]
    exact loss_nonneg hs hd.le hv.le u
  exact ⟨hl,smooth_mono ha hl hw (Leakage.loss_le_arm hs hd.le hv)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Retained.Compare
end
