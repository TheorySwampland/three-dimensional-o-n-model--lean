module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Center

/-! Every continuous linear identity satisfied on the whole arc holds coefficient by coefficient, including identities between two widths. -/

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

open scoped NNReal

namespace Series

variable {S : P → Q → Prop} {f : ℝ → Map P Q} {K t : ℝ} {s : ℝ≥0}
    (e : Series S f K s t)

def formal (e : Series S f K s t) : FormalMultilinearSeries ℝ ℝ (Map P Q) :=
  fun k => ContinuousMultilinearMap.mkPiRing ℝ (Fin k) (e.z k)

theorem formal_coeff (k : ℕ) : e.formal.coeff k = e.z k := by
  simp [formal,FormalMultilinearSeries.coeff,ContinuousMultilinearMap.mkPiRing_apply]

theorem atCenter (hs : 0 < s) : HasFPowerSeriesAt f e.formal t := by
  rw [hasFPowerSeriesAt_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show 0 < (s : ℝ) from hs)] with x hx
  simp only [formal_coeff]
  exact e.sum x (by simpa only [Metric.mem_ball,dist_zero_right] using hx)

theorem preserve (hs : 0 < s) (L : Map P Q →L[ℝ] ℝ)
    (h : ∀ y, L (f y) = 0) (k : ℕ) : L (e.z k) = 0 := by
  rw [← e.formal_coeff k]
  exact coefficient_mem (e.atCenter hs) L.ker L.isClosed_ker (.of_forall h) k

theorem vanish (hs : 0 < s) (p : P) (g : Table.Map Q)
    (h : ∀ y, f y g p = 0) (k : ℕ) : e.z k g p = 0 :=
  e.preserve hs ((ContinuousLinearMap.apply ℝ ℝ g).comp (atRow p)) h k

theorem match_value (hs : 0 < s) (p q : P) (g h : Table.Map Q)
    (a b : ℝ) (he : ∀ y, a * f y g p = b * f y h q) (k : ℕ) :
    a * e.z k g p = b * e.z k h q := by
  let L := ((ContinuousLinearMap.apply ℝ ℝ g).comp (atRow p))
  let R := ((ContinuousLinearMap.apply ℝ ℝ h).comp (atRow q))
  exact sub_eq_zero.mp (e.preserve hs (a • L - b • R) (fun y => sub_eq_zero.mpr (he y)) k)

end Series

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
