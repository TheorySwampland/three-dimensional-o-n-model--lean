module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Identify.Common
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local.Recover
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local.Visible
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Identify.Zoom

/-! The open set of visible points is chosen using the reference
alone. Every pair of clusters thus agrees on the same open set before
each is separately returned to the required mesh. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Identify

open Critical Collision Filter QFTInfra.Foundation

variable {ν : State} {S : LatticeFamily} {p : RealTest} {d : Spacing} {Δ : ℝ}
    {D : Set (Point 2)} {A : Source}

theorem agreement (h : Regular ν (adjust d (probeUnit ν S p)) Δ) (hS : IsRawField S)
    (hp : p ≠ 0) (hg : GridLimit ν (adjust d (probeUnit ν S p)) (powerKernel Δ))
    (ho : IsOpen D) (hne : D.Nonempty) (ha : SupportedIn D A)
    (hl : LocalConvergence ν S p D A) :
    ∀ μ ∈ Orbit.cluster ν S p d, ∀ η ∈ Orbit.cluster ν S p d, Agrees μ η Set.univ := by
  obtain ⟨ρ,hr,q,hq⟩ := Orbit.selected h hS hp hg ho hne ha hl
  obtain ⟨ε,he,hc⟩ := common hq hp hr ha hl
  obtain ⟨V,hV,hne',hd,hv⟩ := Local.open_visible hq ho hne ha he
  have local_eq (μ) (hm : μ ∈ Orbit.cluster ν S p d) : Agrees ρ μ V :=
    (identity_match hq hp hm).diagonal ho ha (hc μ hm) hd hv
  refine global_agreement h hS hp hV hne' ?_
  intro μ hm η hn C hs n
  exact (local_eq μ hm C hs n).symm.trans (local_eq η hn C hs n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Identify
