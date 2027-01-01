module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.BulkKernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Kernel

/-! Move the origin to the requested reading without changing the coefficients selected at the original center. -/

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

open scoped NNReal

variable {S : P → Q → Prop} {f : ℝ → Map P Q} {s : ℝ≥0} {t : ℝ}

def Series.displace (e : Series S f K s t) (z : ℝ) :
    Series S (fun p => f (t+z+p)) K s (-z) where
  z := e.z
  bound := e.bound
  normal := e.normal
  support := e.support
  sum p hp := by rw [← add_assoc,add_neg_cancel_right]; exact e.sum p hp

namespace Shell

variable {B : ℝ → Operator} {a₀ θ : Wide} (e : Expansion B K s t)
    (hs : 0 < s) (h : ∀ x, Law F u r a₀ (B x)) (hw : a₀.val < θ.val) (hK : 1 ≤ K)

theorem translate (z : ℝ) (hz : ‖z‖ < (s:ℝ)) (ha : a₀.val ≤ a.val)
    (w : Fiber F u r X) (P : Table.Map (Site × Fiber F u r X)) :
    HasSum (fun n : ℕ => z^n * N.eval _ ((bare e hs h hw hK X).run a n w) P)
      (∑ m ∈ Finset.range w.val.1, if IsPoint w.val m then
        B (t+z) (test P (mark m w)) (a,m,w.val) else 0) := by
  have he := reverse (e.displace z) hs (fun p => h (t+z+p)) hw hK
    (by rwa [norm_neg]) ha w P
  rw [neg_neg,add_zero] at he
  exact he

end Shell

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
