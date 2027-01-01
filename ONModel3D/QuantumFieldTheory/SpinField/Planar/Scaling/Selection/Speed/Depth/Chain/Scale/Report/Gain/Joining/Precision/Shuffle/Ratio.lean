module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Addition

/-! Point insertions with a fixed unweighted amplitude keep their two normalization factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare

open MeasureTheory Network Network.Flow
open Letter.Period.Magnetic (N)
open Acceleration.Start (damp damp_bound measurable_damp width width_step width_lower
  width_upper width_zero drop Source Channel)
open Acceleration.Support (Fiber Space)
open scoped Classical
variable {κ : Type} {F : Frame κ} {u r B : ℝ} {X : Finset Site}
    {η θ a b : Wide} {l k m n : ℕ}
    (D : Bare F u r X η θ B)
open Acceleration.Start.Local (Row)
open Slot (price_pos)
variable {w : Fiber F u r X} {P : Wide → N (Site × Fiber F u r X)}
    {C : ℝ}

theorem ratio (F : Frame κ) (a b : Wide) (v z : Flow.Family) (c : ℝ) :
    (c * Slot.price F b.val z / Slot.price F b.val v) * damp F (b.val-a.val) z =
      damp F (b.val-a.val) v * (c * Slot.price F a.val z / Slot.price F a.val v) := by
  rw [div_mul_eq_mul_div,mul_assoc,Acceleration.Start.price_damp,sub_sub_cancel,
    ← mul_div_assoc,div_eq_div_iff (price_pos ..).ne' (price_pos ..).ne']
  calc
    _ = (c * Slot.price F a.val z) *
        (Slot.price F b.val v * damp F (b.val-a.val) v) := by
      rw [Acceleration.Start.price_damp,sub_sub_cancel]
    _ = _ := by ring

theorem point_balance (w : Fiber F u r X) (y : Site × Fiber F u r X) (c : ℝ) :
    Balance w (fun a => (c * Slot.price F a.val y.2.val / Slot.price F a.val w.val) •
      N.dirac y) := by
  intro a b h
  rw [map_smul,reprice,N.push_dirac,id_eq,smul_smul,smul_smul,ratio]

theorem Natural.add {E : Bare F u r X η θ C} (h : D.Natural) (he : E.Natural) :
    (D.add E).Natural := by
  intro a b ha hab hb i y
  simp only [Bare.add,map_add,h a b ha hab hb i,he a b ha hab hb i,smul_add]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare
end
