module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Return

/-! Distribute the derivative of the magnetic unit over the original legs, retaining their individual registration in every coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Transfer

open Filter MeasureTheory Set
open Letter.Period.Magnetic (N normal)
open scoped Topology

variable {P Q R : Type} [MeasurableSpace P] [MeasurableSpace Q] [MeasurableSpace R]

open Network.Flow.Room
open Support (Carrier Fiber)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {q : Flow.Sphere}
    {r u K c : ℝ} {w v : Flow.Family} {X : Finset Site} {a : Wide}

namespace Drift

open Precision.Seed (Bare)
open Start.Contact (PointRow)
open scoped NNReal

def point (F : Frame κ) (u r : ℝ) (X : Finset Site)
    {z : ℝ} (h : ‖z‖ ≤ K) : PointRow F u r X K where
  run m w := z • N.dirac (Shell.mark m w,w)
  test m f := by
    simp only [map_smul,_root_.smul_apply,smul_eq_mul,N.eval_dirac]
    exact ((Table.measurable f).comp ((Shell.measurable_mark m).prodMk measurable_id)).const_mul _
  nonneg := (norm_nonneg _).trans h
  bound m w _ := by
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (N.norm_dirac_le _)).trans h
  located m w hm _ _ hw f hf := by
    rw [map_smul,_root_.smul_apply,N.eval_dirac,
      hf _ (Shell.mark_mem w hm) (hw.enlarge le_rfl (Finset.subset_insert ..)),smul_zero]

def sum (w : Fiber F u r X) (f : Table.Map (Site × Fiber F u r X)) :=
  ∑ m ∈ Finset.range w.val.1, if IsPoint w.val m then f (Shell.mark m w,w) else 0

theorem point_eval {z : ℝ} (h : ‖z‖ ≤ K) (w : Fiber F u r X)
    (f : Table.Map (Site × Fiber F u r X)) :
    N.eval _ ((point F u r X h).row.run w) f = z * sum w f := by
  rw [sum,Finset.mul_sum]
  refine ((point F u r X h).eval_all w f).trans (Finset.sum_congr rfl fun m _ => ?_)
  rw [PointRow.step]
  split
  · change N.eval _ (z • N.dirac _) _ = _
    rw [map_smul,_root_.smul_apply,N.eval_dirac,smul_eq_mul]
  rw [map_zero,_root_.zero_apply,mul_zero]

variable {f : ℝ → ℝ} {s : ℝ≥0} {t : ℝ} {a₀ θ : Wide}

def bare (F : Frame κ) (u r : ℝ) (X : Finset Site) (e : VectorSeries.Series f K s t)
    (hw : a₀.val < θ.val) (hK : 1 ≤ K) : Bare F u r X a₀ θ K :=
  Bare.ofRows hw hK fun _ j => (point F u r X (e.bound j)).row

def rooted (F : Frame κ) (u r H : ℝ) (e : VectorSeries.Series f K s t)
    (hw : a₀.val < θ.val) (hK : 1 ≤ K) : Bare.Rooted F u r H a₀ θ K :=
  Bare.Rooted.ofRows hw hK fun X _ _ _ j => (point F u r X (e.bound j)).row

theorem translate (e : VectorSeries.Series f K s t) (hw : a₀.val < θ.val) (hK : 1 ≤ K)
    (z : ℝ) (hz : ‖z‖ < (s:ℝ)) (a : Wide) (w : Fiber F u r X)
    (P : Table.Map (Site × Fiber F u r X)) :
    HasSum (fun j => z^j * N.eval _ ((bare F u r X e hw hK).run a j w) P)
      (f (t+z) * sum w P) := by
  refine ((e.sum z hz).mul_right (sum w P)).congr_fun fun j => ?_
  change _ * N.eval _ ((point F u r X (e.bound j)).row.run w) P = z^j • e.z j * _
  rw [point_eval,smul_eq_mul,mul_assoc]

end Drift

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
