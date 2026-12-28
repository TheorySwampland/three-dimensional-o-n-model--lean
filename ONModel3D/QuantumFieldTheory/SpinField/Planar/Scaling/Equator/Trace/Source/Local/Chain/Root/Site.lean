module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Root.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Probe.Center

/-! The retained posterior probes give the sum of the physical
centered readings in the active lattice cells, with the original
magnetic product as spectator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report.External

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed (Observable)
open Stress.Fixed.Construction
open Mesh Posterior
open Mesh.Chain (Jet Label translation)
open Selection.Observation.Estimate.Ward.Detector (marks picked translate_change)
open Response (mesh)

open Mesh.Root (Nets Trim)
open Response.Flux (Flat field)
open Response.Root (Contains localTable anchor_error)
open Selection.Observation.Estimate.Discrete.Common
open Stress (position)

variable {N : Nets} {b : Bool} {w : Nets.Sample} {R : Finset Site}
    {A : Stokes.Potential} {m n K : ℕ} {x v : Fin m → Point 2} {h M Q : ℝ}

def recorded (N : Nets) (b : Bool) (ν : Grid.Law) (W : Grid.Window)
    (n : ℕ) (h M : ℝ) (A : Stokes.Potential) (R : Finset Site)
    (X : Observable) (w : Nets.Sample) : ℝ :=
  ∑ a ∈ R, ∑ i ∈ N.single w a b,
    Stokes.localPair ν W (Grid.heights N.k N.D) N.k n h M A a X (N.cellRecord b a (w,i))

namespace Frame

variable {ν : Grid.Law} (s : Frame N b w A x v n h M Q R)

include s in
theorem motion (i : Fin m) : Stokes.motion A (x i) = translation (v i) :=
  (s.region.marked i).jet _ (by
    rw [sub_self, norm_zero]
    exact mul_nonneg s.fraction.le (zero_le_one.trans s.depth))

theorem value (hν : IsFreeBoundaryState betaChi ν) (z : Spacing → Spacing)
    (W : Grid.Window) (X : Observable) :
    (∑ i, (s.plan ν z W i).value ν X) = recorded N b ν W n h M A R X w := by
  have he (i : Fin m) : (s.plan ν z W (.inr i)).value ν X = 0 := rfl
  rw [Fintype.sum_sum_type, Finset.sum_eq_zero (fun i _ => he i), add_zero, recorded]
  rw [s.cover.reindex (fun a i =>
    Stokes.localPair ν W (Grid.heights N.k N.D) N.k n h M A a X (N.cellRecord b a (w,i)))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [plan]
  split
  · exact Stokes.site_integral hν W (Grid.heights N.k N.D) N.k n s.fraction M
      (N.anchor w (b,j.val)) (N.cellRecord b _ (w,j.val)) A X
  · rfl

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report.External
end
