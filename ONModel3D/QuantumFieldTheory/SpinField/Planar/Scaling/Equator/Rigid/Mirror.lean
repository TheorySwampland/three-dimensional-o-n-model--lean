module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.ChartDensity
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Multiplier
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Cluster
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Reconstruction
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh.Normalization

/-! Use the joint reflection charts before changing from the box
normalization to the probe. Compact-word cone control is applied to
the very same moment family as the approximating point vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Critical.Rotation (ChartDensity JointMirrors chart chart_injective productTest
  probes probes_bump moment_product radius_tendsto)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {μ : FieldLaw 2}

/-- A single positive scalar transports every chart value. -/
theorem joint_chart (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) :
    ∃ (M : MomentFamily 2) (K : Rotation.Kernel 2) (c : ℝ), 0 < c ∧
      JointMirrors M ∧ ChartDensity M K ∧
      ∀ n (l : Fin n → Fin 2) (X : Config 2 n), X ∈ chart n →
        Magnetic.kernel μ n l X = c ^ n * K n l X := by
  have hv := (cluster_unit hν hS hp hμ).2
  obtain ⟨a, ha, hl⟩ := hμ
  let hi := Mesh.input_of_free hν
  let z := varianceUnit ν hi.positive.twoPoint_nonneg
  have hF := Mesh.normalized_of_lattice (lattice_scaled hS z)
  obtain ⟨k, P, M, _, hk, _, hj, _⟩ := hi.arbitrary_mesh hF a ha
  have hn : P.toMeasure ≠ Measure.dirac (0 : Field 2) := by
    intro he
    have hpos := hj.nondegenerate.2 0 p hp
    rw [he, integral_dirac] at hpos
    simp at hpos
  obtain ⟨c, hc⟩ := (multiple_on_mesh hS (probe_pos hν hS hp)
    (ha.subseq hk) (w := z) hj.convergence.1 hn (hl.comp hk.tendsto_atTop) hv).symm
  have hm := JointMirrors.of_joint hj.joint hi.reflected hi.positive hi.pressure hj.vanishing
  obtain ⟨_, hK⟩ := hj.density
  obtain ⟨K, hd⟩ := hK.exists_chart hj.moments hm hj.separated
  refine ⟨M, K, c.val, c.property, hm, hd, ?_⟩
  intro n l X hX
  have hlim := hd.product_limit l hX (probes X) _ radius_tendsto
    (Eventually.of_forall (probes_bump X))
  have hr := ((Complex.continuous_re.tendsto _).comp hlim).const_mul (c.val ^ n)
  simp only [Complex.ofReal_re] at hr
  simp only [Magnetic.kernel, ite_eq_left (chart_injective hX)]
  apply Tendsto.limUnder_eq
  refine hr.congr fun j => ?_
  simp only [Function.comp_apply, FirstZero.Ball.RealWord, hc, mixedMoment_map_smul]
  erw [moment_product hj.moments l (probes X j), Complex.ofReal_re]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
end
