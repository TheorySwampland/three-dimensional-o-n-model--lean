module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle.Ratio

/-! Reprice the actual volume insertion at a point of the integration domain, including the vacancy cutoff. -/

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
open Acceleration.Start.Local
variable {U T b₀ : ℝ} (p : Acceleration.Start.Local.Placement F u r U T b₀)

include p in
theorem density_balance (i : Fin F.ends.count) (n : ℕ) (w : Fiber F u r X)
    {z : Volume.Space} (hz : z ∈ region r X) (a b : Wide) :
    restrictDensity F i T b₀ b n (w.val,z) * damp F (b.val-a.val) (output i T b₀ n w z).2.val =
    damp F (b.val-a.val) w.val * restrictDensity F i T b₀ a n (w.val,z) := by
  by_cases h : (w.val,z) ∈ vacant F T b₀
  · have he := (p.support (Finset.Subset.refl X) w.property hz h i n).1
    rw [he,restrictDensity,restrictDensity,Set.indicator_of_mem h,Set.indicator_of_mem h]
    dsimp only [density]
    rw [mul_assoc,ratio,mul_left_comm]
  rw [restrictDensity,restrictDensity,Set.indicator_of_notMem h,Set.indicator_of_notMem h,
    zero_mul,mul_zero]

theorem piece_balance (i : Fin F.ends.count) (w : Fiber F u r X) (n : ℕ) :
    Balance w (fun a => (p.piece X i a n).row.run w) := by
  intro a b h
  apply N.ext
  intro f
  rw [reprice,N.eval_push,map_smul,_root_.smul_apply,smul_eq_mul,p.piece_eval,p.piece_eval,
    ← integral_const_mul]
  refine setIntegral_congr_fun (region_measurable r X) fun z hz => ?_
  rw [N.pull_apply,id_eq,← mul_assoc,density_balance p i n w hz,mul_assoc]

theorem subtract_balance (w : Fiber F u r X) :
    Balance w (fun _ => (p.subtract X).row.run w) := by
  intro a b h
  apply N.ext
  intro f
  rw [reprice,N.eval_push,map_smul,_root_.smul_apply,smul_eq_mul,p.subtract_eval,p.subtract_eval,
    ← integral_const_mul]
  refine setIntegral_congr_fun (region_measurable r X) fun z _ => ?_
  rw [N.pull_apply,id_eq,mul_left_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare
end
