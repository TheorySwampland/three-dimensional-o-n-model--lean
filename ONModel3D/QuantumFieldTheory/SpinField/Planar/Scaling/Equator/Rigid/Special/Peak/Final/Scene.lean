module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Start

/-! Choose the quiet family and the scalar preparation on the
same Gaussian trajectory. The neighbourhood used for the visits
is contained in both preparation domains. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter Set Stress.Fixed
open Equator.Quiet.Profile
open Loop.Time (Ready)
open Peak.Curvature (Chart)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}

structure Scene (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) where
  R : Run ν S p
  a : ℝ
  b : ℝ
  z : ℝ
  gate : ℕ → ℝ
  C : ℝ
  γ : ℝ
  ready : Ready (Plane.entropy ν) a b z gate C γ
  initial : Start hν hS hp R (quietLaws ν S p a b z gate)

theorem scene (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) :
    Nonempty (Scene hν hS hp) := by
  obtain ⟨R⟩ := run hν hS hp
  obtain ⟨a,b,z,gate,C,γ,hr⟩ := Axis.MagneticNet.critical_ready hν hS hp
  obtain ⟨_,hc,hF⟩ := quiet_family hν hS hp hr
  obtain ⟨I⟩ := start hν hS hp R hc hF
  exact ⟨⟨R,a,b,z,gate,C,γ,hr,I⟩⟩

namespace Scene

variable {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {hp : p ≠ 0} (s : Scene hν hS hp)

abbrev F := quietLaws ν S p s.a s.b s.z s.gate

theorem primary : s.F ⊆ primaryLaws ν S p :=
  (quiet_family hν hS hp s.ready).2.2

def O := s.initial.O ∩ s.initial.U

theorem covers : ∀ P ∈ s.F, s.O ∈ 𝓝 P := fun _ hP =>
  inter_mem (s.initial.open_set.mem_nhds (s.initial.contains hP)) (s.initial.covers _ hP)

theorem signal :
    Peak.Curvature.Signal (series ν S p) s.F
      (Selection.Observation.Estimate.Discrete.signal s.R.V) s.R.t₀ s.R.K :=
  local_signal s.R.reading.station s.primary

theorem shift : Peak.Curvature.FixedShift (series ν S p) s.F :=
  fixed_shift hν hS hp s.primary

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
