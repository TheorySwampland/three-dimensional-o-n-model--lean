module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Halo.Charge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Restore the actual density kernel in a single time slot. The budget identity is needed only almost everywhere on the original integration region. -/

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

variable {μ : Measure Q} [SFinite μ]
    {v : P × Q → ℝ} {g : P × Q → ℝ} {b : P → ℝ}
    {Y : F.Quantity o (P × Q)} {c : Flow.Weight P} {K : ℝ}
    (T : F.Tables) (u : Wide) (n : ℤ)

theorem slot_integral (h : Timed F τ v Y) (hτ : τ ∈ Set.Ioo (0:ℝ) 1)
    (hc : Y.weight = c.pull Prod.fst measurable_fst)
    (hg : Measurable g) (hK : 0 ≤ K)
    (hi : ∀ p, Integrable (fun y => g (p,y)) μ) (hb : ∀ p, ∫ y, |g (p,y)| ∂μ ≤ K)
    (z : Priced μ g v b) (p : P) :
    slot (h.integral hτ hc hg hK hi hb z) T u n p =
      ∫ y, g (p,y) * slot h T u n (p,y) ∂μ := by
  change τ^n.natAbs * b p * z.op (h.map T) (u,n,p) * c.level u p = _
  rw [Priced.op_apply,← integral_const_mul,← integral_mul_const]
  refine integral_congr_ae ?_
  filter_upwards [z.paid p] with y hy
  rw [slot,hc]
  change _ = g (p,y) * (τ^n.natAbs * v (p,y) * h.map T (u,n,p,y) * c.level u p)
  rw [← mul_assoc, mul_assoc (τ^n.natAbs) (b p),hy]
  ring

theorem slot_average (h : Timed F τ v Y) (hτ : τ ∈ Set.Ioo (0:ℝ) 1)
    (hc : Y.weight = c.pull Prod.fst measurable_fst)
    (hg : Measurable g) {A : P → ℝ} (hA : Measurable A) (hp : ∀ p, 0 < A p)
    (hK : 0 ≤ K) (z : Priced μ (Flow.fairKernel μ g A K) v b)
    (p : P) (hf : Flow.Fair μ g A K p) :
    slot (h.average hτ hc hg hA hp hK z) T u n p =
      ∫ y, g (p,y) * slot h T u n (p,y) ∂μ := by
  erw [Timed.average,slot_rescale,slot_average_scale,slot_integral,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  rw [Flow.fairKernel,ite_eq_left hf,← mul_assoc]
  field_simp [(hp p).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Halo
end
