module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Measure

/-! Only the increase in the number of marks is discounted. On an inward
arm the increase is exactly its depth, while a scalar term incurs no
discount. Keep the location as part of the output measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local

open Network Network.Flow MeasureTheory
open Letter.Period.Magnetic (N)
open Support (Fiber)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r U T b : ℝ} {X : Finset Site}

namespace Row

variable {a C : ℝ} (ha : 1 ≤ a)

def depth (x : Fiber F u r X) := Flow.count x.val.2

theorem depth_measurable : Measurable (depth : Fiber F u r X → ℕ) :=
  (measurable_family (fun _ => measurable_count) :
    Measurable fun w : Flow.Family => Flow.count w.2).comp measurable_subtypeVal

def rebate (a : ℝ) (n : ℕ) (x : Site × Fiber F u r X) := (a⁻¹)^(depth x.2 - n)

theorem rebate_measurable (a : ℝ) (n : ℕ) :
    Measurable (rebate a n : Site × Fiber F u r X → ℝ) :=
  (measurable_from_nat (f := fun m : ℕ => (a⁻¹)^(m-n))).comp
    (depth_measurable.comp measurable_snd)

include ha in
theorem rebate_le (n : ℕ) (x : Site × Fiber F u r X) : |rebate a n x| ≤ 1 := by
  have h := (inv_pos.mpr (one_pos.trans_le ha)).le
  rw [rebate,abs_of_nonneg (pow_nonneg h _)]
  exact pow_le_one₀ h (inv_le_one_of_one_le₀ ha)

local notation "E" => Site × Fiber F u r X

def reduce (n : ℕ) : N E →L[ℝ] N E :=
  N.push id (rebate a n) measurable_id (rebate_measurable a n) zero_le_one (rebate_le ha n)

def testAt (n : ℕ) : Table.Map E →L[ℝ] Table.Map E :=
  N.pull id (rebate a n) measurable_id (rebate_measurable a n) zero_le_one (rebate_le ha n)

theorem testAt_apply (n : ℕ) (f : Table.Map E) (x : E) :
    testAt ha n f x = (a⁻¹)^(depth x.2-n) * f x := rfl

theorem reduce_eval (n : ℕ) (μ : N E) (f : Table.Map E) :
    N.eval _ (reduce ha n μ) f = N.eval _ μ (testAt ha n f) := rfl

theorem reduce_norm (n : ℕ) :
    ‖(reduce ha n : N E →L[ℝ] N E)‖ ≤ 1 := N.norm_push_le ..

end Row

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local
end
