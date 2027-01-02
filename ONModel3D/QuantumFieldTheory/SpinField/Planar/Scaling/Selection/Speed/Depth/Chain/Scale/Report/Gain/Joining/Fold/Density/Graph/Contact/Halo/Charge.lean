module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Halo.Slot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Scaling a measured slot uses the coefficient actually retained by the original diagram. The new weight cancels before any summation over time or over shells. -/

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

variable (T : F.Tables) (u : Wide) (n : ℤ)

theorem slot_rescale (h : Timed F τ a S) (c : Flow.Weight P) (m : P → ℝ)
    (hm : Measurable m) {K : ℝ} (hK : 0 ≤ K) (p : P) :
    slot (h.rescale c m hm hK) T u n p =
      Flow.Weight.trim S.weight c m K p * slot h T u n p := by
  change τ^n.natAbs * a p * (Flow.Weight.trim S.weight c m K p *
    (S.weight.level u p / c.level u p) * h.map T (u,n,p)) * c.level u p = _
  have hp := c.level_pos u p
  rw [slot]
  field_simp

theorem slot_scale (h : Timed F τ a S) (c : Flow.Weight P) (m : P → ℝ)
    (hm : Measurable m) (p : P) :
    slot (h.scale c m hm) T u n p =
      Flow.Weight.trim S.weight c m F.bound p * slot h T u n p :=
  slot_rescale T u n h c m hm F.bound_nonneg p

theorem slot_average_scale {c : Flow.Weight P} {A : P → ℝ} (hA : Measurable A)
    (hp : ∀ p, 0 < A p) (p : P) :
    Flow.Weight.trim c (c.grow A hA hp) A 1 p = A p := by
  apply Flow.Weight.trim_eq
  change |A p| * c.amp p * Real.exp (max 0 (c.size p - c.size p)) ≤ 1*(c.amp p*A p)
  rw [sub_self,max_self,Real.exp_zero,mul_one,one_mul,abs_of_pos (hp p),mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Halo
end
