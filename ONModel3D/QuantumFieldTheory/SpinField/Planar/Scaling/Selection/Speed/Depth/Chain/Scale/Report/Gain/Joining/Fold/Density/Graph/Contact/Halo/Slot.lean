module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Source
import Mathlib.Tactic.Ring

/-! Keep one signed slot with its original time and diagram weights restored. Pullback and the finite output normalization preserve each such slot separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Halo

open Filter MeasureTheory Network
open Network.Flow (Frame Wide Tuning Symbol)
open Time (Timed Priced Margin)
open scoped Topology Classical

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {κ : Type} {F : Frame κ} {o : F.Tables} {τ : ℝ}
    {a : P → ℝ} {S : F.Quantity o P}

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1536

def slot (h : Timed F τ a S) (T : F.Tables) (u : Wide) (n : ℤ) (p : P) :=
  τ^n.natAbs * a p * h.map T (u,n,p) * S.weight.level u p

variable (T : F.Tables) (u : Wide) (n : ℤ)

theorem slot_pull (h : Timed F τ a S) (f : Q → P) (hf : Measurable f) (q : Q) :
    slot (h.pull f hf) T u n q = slot h T u n (f q) := by
  change τ^n.natAbs * a (f q) * (1 * h.map T (u,n,f q)) * S.weight.level u (f q) = _
  rw [one_mul]
  rfl

theorem slot_finite [Fintype P] [DiscreteMeasurableSpace P]
    (h : Timed F τ a S) (p : P) : slot h.finite T u n p = slot h T u n p := by
  change τ^n.natAbs * 1 * (a p/1 * h.map T (u,n,p)) * S.weight.level u p = _
  rw [mul_one,div_one,← mul_assoc]
  rfl

theorem slot_added {I : Type*} [Fintype I] {Y : I → F.Quantity o P}
    {c : Flow.Weight P} {hc : ∀ i, (Y i).weight = c}
    (h : ∀ i, Timed F τ a (Y i)) (p : P) :
    slot (Timed.added (hc := hc) h) T u n p = ∑ i, slot (h i) T u n p := by
  have he : (Timed.added (hc := hc) h).map T (u,n,p) = ∑ i, (h i).map T (u,n,p) :=
    map_sum (Table.eval (u,n,p)) _ _
  rw [slot,he,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [slot,hc]
  rfl

theorem slot_weigh (h : Timed F τ a S)
    (Y : F.Quantity o P) (hy : Y.weight = Flow.Weight.one) (p : P) :
    slot (h.weigh Y hy) T u n p = slot h T u n p * Y.map T (u,p) := by
  change τ^n.natAbs * a p * (h.map T (u,n,p) * Time.repeatAt P (Y.map T) (u,n,p)) *
    S.weight.level u p = _
  rw [Time.repeat_apply,slot]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Halo
end
