module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Increment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Weight

/-! Reading a discounted arm on the high table leaves exactly the
weight of the input graph. This holds before summing the depths or
integrating over positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local

open Network Network.Flow MeasureTheory
open Letter.Period.Magnetic (N)
open Support (Fiber)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r U T b : ℝ} {X : Finset Site}

variable {G : Frame κ} {c : ℝ}

theorem new_marks (hc : 0 < c) (V : Flow.Family → ℝ) {w q : Flow.Family} {n : ℕ}
    (h : count q.2 = count w.2 + n) :
    (c⁻¹)^n * Calibration.High.weight c V q = c^count w.2 * V q := by
  rw [Calibration.High.weight,h,pow_add,inv_pow,← mul_assoc,← mul_assoc,mul_comm _ (c^count w.2),
    mul_assoc,mul_assoc,inv_mul_cancel_left₀ (pow_pos hc _).ne']

namespace Placement

variable (p : Placement F u r U T b)

include p in
theorem output_balance (hc : 0 < c) (V : Flow.Family → ℝ) (i : Fin F.ends.count)
    (n : ℕ) (w : Fiber F u r X) (y : Volume.Space)
    (hy : y ∈ region r X) (hv : (w.val,y) ∈ vacant F T b) :
    (c⁻¹)^n * Calibration.High.weight c V (output i T b n w y).2.val =
      c^count w.val.2 * V (output i T b n w y).2.val :=
  new_marks hc V (w := w.val) (p.output_depth w i n y hy hv)

end Placement

variable [Fintype κ]

def vacuumTerm (F : Frame κ) (v : κ → ℝ) (V : Flow.Family → ℝ) (n : ℕ) :=
  ∑ i, (F.ratio.val^3)^(n+1) * V (Flow.join Flow.vacant (Slot.arm F n (F.lowWord i))) *
    amplitude F v i

omit [Fintype κ] in
theorem vacuum_marks (F : Frame κ) (i : Fin F.ends.count) (n : ℕ) :
    count (Flow.join Flow.vacant (Slot.arm F n (F.lowWord i))).2 = n := by
  have h (q : Critical.Spacing) (w : Flow.Family) :
      count (Slot.shrinkBy q w).2 = count w.2 := count_scale q w.2
  have h₀ : count Flow.vacant.2 = 0 := Finset.sum_of_isEmpty (ι := Fin 0) _
  rw [count_join,h₀,Slot.arm,count_join,count_ring,h,
    Frame.lowWord,Pattern.count_at,add_zero,zero_add]

theorem vacuum_balance (F : Frame κ) (hc : 0 < c) (V : Flow.Family → ℝ)
    (v : κ → ℝ) (n : ℕ) :
    (c⁻¹)^n * vacuumTerm F v (Calibration.High.weight c V) n = vacuumTerm F v V n := by
  rw [vacuumTerm,vacuumTerm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Calibration.High.weight,vacuum_marks,inv_pow,← mul_assoc,mul_left_comm (c^n)⁻¹,
    inv_mul_cancel_left₀ (pow_pos hc _).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local
end
