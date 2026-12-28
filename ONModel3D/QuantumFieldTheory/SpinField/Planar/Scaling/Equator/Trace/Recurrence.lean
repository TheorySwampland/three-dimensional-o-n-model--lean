module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse.Criterion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse.Bounded
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse.Curl

/-! # Recurrence of the trace experiment from finite lattice tests -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace

open Critical NonGaussian Orbit Filter
open Collision (State)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {e : Experiment ν}
    {T : ℕ → Stencil} {R r : ℕ → ℕ} {B M q : ℝ}

/-- The moving support test needs one box for the tensor entries.
It places no support restriction on the whole scalar ray. -/
theorem Experiment.sparse_of_entries (hν : IsFreeBoundaryState betaChi ν)
    (he : e.mirror = Sparse.mirrors T R ν) (hr : Prediction.Shrinks r (fun n => n+1))
    (hs : ∀ᶠ n in atTop, 1 ≤ r n ∧ (T n).base ≤ r n ∧ (T n).region ⊆ box (r n))
    (hR : ∀ᶠ n in atTop, (R n:ℝ) ≤ B * (n+1))
    (hm : ∀ i, ∀ᶠ n in atTop, Stress.Fixed.prediction ((T n).value i 1) (r n) ≤ M) :
    (e.trial hν).Sparse :=
  Sparse.sparse_of_limit hν (by rw [he]; exact Sparse.bounded_prediction hν hr hs hR hm)

/-- The genuine spin covariance can be used directly with the magnetic
experiment when the finite-update errors have a positive power. -/
theorem Experiment.Covers.measured_of_updates (hw : e.Covers S p)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (he : e.mirror = Sparse.mirrors T R ν) (hq : 0 < q) (hB : 0 ≤ B)
    (h : ∀ᶠ n in atTop, Sparse.Oscillation (Sparse.stride n)
      (Sparse.response T R n - Sparse.response T R (n/2)) (B / (n:ℝ)^q)) :
    Rigid.Measured ν S p :=
  hw.measured hν hS hp (by rw [he]; exact Sparse.all_scales hν hq hB h)

/-- With a signed column budget one retains the angular equality
test. No prior bound on a sum of the scalar heat readings is used. -/
theorem measured_of_budget {m δ A : FieldLaw 2 → ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : e.Covers S p)
    (hr : ∀ (k : ℕ → ℕ) (Q : FieldLaw 2), Tendsto k atTop atTop →
      Tendsto (sample ν S p ∘ k) atTop (𝓝 Q) →
      Tendsto (Mirror.reading e.mirror ∘ k) atTop (𝓝 (A Q)))
    (he : e.mirror = Sparse.mirrors T R ν) (hb : Sparse.Budget ν T R)
    (hi : Increment (clusterLaws ν S p) (timeAct p) m δ)
    (ha : ∀ P ∈ equality (clusterLaws ν S p) (timeAct p) δ,
      Nonempty (Law.Trace.AxisSpectrum (fun u => A (timeAct p u P))))
    (hm : ∃ q : ℝ, ∀ P ∈ clusterLaws ν S p, m P = q) :
    Rigid.Measured ν S p :=
  (Experiment.tracks hν hr).measured_of_constant (hw.tests hν) (hb.sparse hν he)
    hν hS hp hi ha hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace
end
