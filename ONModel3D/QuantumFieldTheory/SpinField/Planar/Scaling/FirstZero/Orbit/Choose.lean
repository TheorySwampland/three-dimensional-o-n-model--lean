module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Rescale
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Dense

/-! One and the same sample has a strictly negative connected
four-point function and both uniform returns of its split readings. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit

open Critical Collision Filter QFTInfra.Foundation

variable {ν : State} {S : LatticeFamily} {p : RealTest} {d : Spacing} {Δ : ℝ}
    {D : Set (Point 2)} {A : Source}

theorem selected (h : Regular ν (adjust d (probeUnit ν S p)) Δ) (hS : IsRawField S)
    (hp : p ≠ 0) (hg : GridLimit ν (adjust d (probeUnit ν S p)) (powerKernel Δ))
    (ho : IsOpen D) (hne : D.Nonempty) (ha : SupportedIn D A)
    (hl : LocalConvergence ν S p D A) :
    ∃ μ ∈ cluster ν S p d, ∃ q, Selected ν S (adjust d (probeUnit ν S p)) μ Δ q := by
  obtain ⟨F, hm, hF⟩ := family h hS hp hg
  obtain ⟨q, hd, hu, hcd, hcu⟩ := dense_return hF
  obtain ⟨B, hB, ⟨t, ht, hlim⟩, _⟩ := positive_parameter h.free hS hp ho hne ha hl
  have hpos : 0 < first (F q.main) B := by
    rw [first_cluster h.free hS hp (hm q.main) hB.valid hlim]
    exact mul_pos (pow_pos d.property _) ht
  exact ⟨F q.main, hm q.main, q, hF q.main, strict h.free hS hp (hm q.main) hB.valid hpos,
    returns_down hF hd hcd, returns_up hF hu hcu⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit
