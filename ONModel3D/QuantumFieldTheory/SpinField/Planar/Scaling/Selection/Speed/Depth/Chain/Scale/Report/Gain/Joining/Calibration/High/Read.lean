module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Bridge

/-! Weighted diagram readings on the two actual template lists. The
extra mark factors cancel precisely against the raised Laurent radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High

open Network Network.Flow Network.Flow.Slot
open Network.Flow.Joint.Change (mixed exterior exterior_advance)
open Critical.Interaction (Kernel)
open Mobius.Table (Kit)
open Stress (magneticExtension)
open Stress.Insertion.Radial (Space)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {a : ℝ} {o : F.Tables} {N : Tuning κ} {K : Kernel 2} {k : Kit κ}
    {Δ : ℝ} {f : (κ → ℝ) →L[ℝ] Space (magneticExtension K) Δ}
    {g : Space (magneticExtension K) Δ →L[ℝ] κ → ℝ} {D : Block κ}
    (z : Realization F N K Δ k f g D)
    (hv : Steady F.cost F.period_pos o (weight a (Flow.reference K Δ k F.protect F.ratio.val)))

local notation "T" => Flow.radial K Δ F.ratio.val

include z hv

theorem table_direct (η : Wide) :
    atLevel 0 (table a o η (F.slice o η.width)) = g.comp f := by
  refine matrix_ext fun i j => ?_
  rw [table_entry hv z.paid,pow_zero,one_mul,← z.pairing o,entry_matrix,bounded_finite]
  rfl

theorem table_ladder (η : Wide) (n : ℕ) :
    atLevel (n+1) (table a o η (F.slice o η.width)) =
      rung F a (n+1) • marked (T) f g D n := by
  refine matrix_ext fun i j => ?_
  rw [table_entry hv z.paid,z.ladders,map_smul,smul_eq_mul,rung,← mul_assoc,mul_comm (a^_)]
  rfl

variable {u γ : ℝ} {η : Wide} (h : Room F u η γ) (p : Placement F u)

omit z hv [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem count_outer (n : ℕ) (i j : Fin F.ends.count) :
    count (join (F.topWord i Frame.unit.2) (Slot.arm F n (F.lowWord j))).2 = n := by
  rw [count_join,Slot.arm,count_join,count_ring,shrinkBy,count_scale,Frame.topWord,Frame.lowWord,
    Pattern.count_at,Pattern.count_at,zero_add,add_zero]

omit [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem table_read (n : ℕ) :
    (exterior F h o (F.slice o η.width)).comp ((a • h.advance n).comp (p.column η)) =
      (a*γ)^(n+1) • marked (T) f g D n := by
  classical
  refine matrix_ext fun i j => ?_
  rw [entry_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    _root_.smul_apply,map_smul,Pi.smul_apply,smul_eq_mul,exterior_advance,F.put_slice,
    hv η,map_smul,smul_eq_mul]
  change _ = _ * entry i j (g.comp ((Channel.rest (T) f g D ^ n).comp ((T).comp f)))
  rw [← mixed z z rfl,mul_pow]
  simp only [weight,count_outer,Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High
end
