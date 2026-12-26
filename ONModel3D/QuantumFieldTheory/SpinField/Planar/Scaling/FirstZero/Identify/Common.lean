module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Identify.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Output
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil.Price

/-! Compare the reference with all clusters in the same field unit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Identify

open Critical Collision Filter QFTInfra.Foundation

variable {ν : State} {S : LatticeFamily} {p : RealTest} {d : Spacing} {Δ : ℝ} {q : Orbit.Cycle}
    {μ η : FieldLaw 2} {D : Set (Point 2)} {A : Source}

theorem identity_match (h : Orbit.Selected ν S (adjust d (probeUnit ν S p)) μ Δ q)
    (hp : p ≠ 0) (hn : η ∈ Orbit.cluster ν S p d) :
    Local.Match μ η D LinearMap.id Δ where
  left := h.regular
  right := Orbit.regular_cluster h.free h.raw hp hn
  unit := h.unit
  lower := by linarith only [h.lower]
  upper := by linarith only [h.upper]
  square := h.square_zero
  maps hf := hf.1
  prices hf hg := by
    have hu := Orbit.unit_cluster h.toRegular h.raw hp h.grid hn
    exact (Pencil.price_integral h.unit hf.1 hg.1).trans
      (Pencil.price_integral hu hf.1 hg.1).symm

theorem common (h : Orbit.Selected ν S (adjust d (probeUnit ν S p)) μ Δ q)
    (hp : p ≠ 0) (hm : μ ∈ Orbit.cluster ν S p d) (ha : SupportedIn D A)
    (hl : LocalConvergence ν S p D A) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ η ∈ Orbit.cluster ν S p d, Local.Common μ η D LinearMap.id A ε := by
  obtain ⟨ε,he,ht⟩ := hl
  refine ⟨ε,he,?_⟩
  rintro η hn _ ⟨B,hb,hs,rfl⟩
  obtain ⟨t,hlim⟩ := ht B hb hs
  exact (Orbit.first_cluster h.free h.raw hp hm (ha.add hb).valid hlim).trans
    (Orbit.first_cluster h.free h.raw hp hn (ha.add hb).valid hlim).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Identify
