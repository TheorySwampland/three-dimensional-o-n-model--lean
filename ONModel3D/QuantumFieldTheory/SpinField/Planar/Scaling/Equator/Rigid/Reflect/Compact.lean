module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect.Reduction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect.Axis

/-! Apply the one-channel test in two actual units. The probe
formulation needs no assumption on the growth of the susceptibility.
The axis formulation only measures correlations of lattice spins. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect

open Critical Critical.Interaction Collision Filter NonGaussian Threshold QFTInfra.Foundation
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {η : ℝ}

theorem samples_lattice (ν : State) (S : LatticeFamily) (p : RealTest) (j : ℕ) :
    LatticeWord ν (samples ν S p j) :=
  ⟨(probeUnit ν S p (mesh j)).val, Collision.cell (mesh j), rfl⟩

theorem sites_eq (ν : State) (j : ℕ) :
    sites ν j = scaled ν (Real.sqrt (axial ν (j+1) / 2))⁻¹ (Collision.cell (mesh j)) := by
  funext n l x
  simp only [sites, siteReading, dite_eq_left (Nat.succ_pos _), scaled, mesh]

theorem sites_lattice (ν : State) (j : ℕ) : LatticeWord ν (sites ν j) := ⟨_, _, sites_eq ν j⟩

variable (hg : Growth ν η) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0)

include hν hS hp

theorem extracts_probe : Extracts (samples ν S p) (probeDimension ν S p) := by
  intro u hu
  obtain ⟨k, Q, hk, hl, _⟩ := probe_extract hν hS hp (vanishing hu)
  have hQ : Q ∈ clusterLaws ν S p := ⟨_, (vanishing hu).subseq hk, hl.1⟩
  obtain ⟨_, _, _, _, ha⟩ := Magnetic.reconstructs hν hS hp hQ
  exact ⟨k, hk.tendsto_atTop, _, _, probe_along hν hS hp (hu.comp hk.tendsto_atTop) hl.1, ha⟩

theorem balanced_probe_iff :
    Balanced (samples ν S p) (probeDimension ν S p) ↔ Measured ν S p :=
  (balanced_iff hν (samples_lattice ν S p) (extracts_probe hν hS hp)).trans (probe_iff hν hS hp)

include hg

theorem extracts_axis : Extracts (sites ν) (axisIndex ν) := by
  intro u hu
  obtain ⟨k, Q, hk, hl, _⟩ := probe_extract hν hS hp (vanishing hu)
  have hQ : Q ∈ clusterLaws ν S p := ⟨_, (vanishing hu).subseq hk, hl.1⟩
  exact ⟨k, hk.tendsto_atTop, _, _, sites_along hg hν hS hp (hu.comp hk.tendsto_atTop) hl.1,
    normalized_analytic hν hS hp hQ⟩

theorem balanced_axis_iff : Balanced (sites ν) (axisIndex ν) ↔ Measured ν S p :=
  (balanced_iff hν (sites_lattice ν) (extracts_axis hg hν hS hp)).trans (axis_iff hg hν hS hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect
