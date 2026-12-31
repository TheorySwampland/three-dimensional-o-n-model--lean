module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Clear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Estimate

/-! A coefficient vanishes below the registered support size,
whether its activity comes from initial selections, explicit
Taylor coefficients, or later operations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Finset
open Acceleration.Start (Operation Recipe)

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {l k m n : ℕ} {D : Operation G}

open Acceleration.Start (collect_zero collect_axis)

variable {R : Recipe V G H} {P : Inputs V G} {h : ℕ} {cut : ℕ → Submodule ℝ G}

structure Registered (R : Recipe V G H) (P : Inputs V G)
    (h : ℕ) (cut : ℕ → Submodule ℝ G) : Prop where
  seed : ∀ l m v, P l m v ∈ cut (l+m)
  operation : ∀ n, Support (R.run n) cut
  read : ∀ n k j, j < h → ∀ x ∈ cut j, R.read n k x = 0

theorem Registered.order (hr : Registered R P h cut) (hn : n < h) :
    series R P n = 0 := by
  refine collect_zero fun l hl => sum_eq_zero fun k hk => ?_
  have hk' := mem_range.mp hk
  ext1 v
  change ((-1:ℝ)^k / k.factorial) • R.read n k (jet (R.run n) (P l) k (n-l-k) v) = 0
  rw [hr.read n k (l+k+(n-l-k)) (by omega) _
    ((hr.operation n).jet_mem (P l) v (fun m => hr.seed l m v) _ _),smul_zero]

theorem series_axis (R : Recipe V G H) (P : Inputs V G) (n : ℕ) (v : V) :
    series R P n (fun _ => (0,v)) = R.read n 0 (P n 0 (fun _ => v)) := by
  rw [series,collect_axis,row_eval,Nat.sub_self,sum_range_one,Nat.sub_zero,
    jet,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,one_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
