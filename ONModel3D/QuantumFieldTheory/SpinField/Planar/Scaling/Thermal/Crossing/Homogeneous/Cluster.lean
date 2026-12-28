module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Unitarity.Interval
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Line
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat.Reconstruction
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Multiplier

/-! The magnetic projection may use the probe-normalized cluster
itself. The separated pair bound passes through the positive
multiplier between the box and probe units. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Unitarity

open Critical Critical.Interaction Collision NonGaussian Filter MeasureTheory QFTInfra.CFT
open scoped Topology

variable {ν : State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}

theorem Word.Estimates.of_cluster (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f) : Word.Estimates Q := by
  obtain ⟨a,ha,hl⟩ := FirstZero.Heat.cluster_limit hν hS hf hQ
  refine ⟨Word.Source.subsequence hν hS (z := fun _ => probeUnit ν S f) hl,
    Equator.Rigid.cluster_orthogonal hν hS hQ,?_⟩
  obtain ⟨k,ρ,_,hk,hw,hn,_⟩ := box_extract hν hS hf ha
  have hd : ρ.toMeasure ≠ Measure.dirac (0 : Field 2) := by
    intro hz
    have hx := hn.2 0 f hf
    rw [hz, integral_dirac] at hx
    simp at hx
  have hv := (cluster_unit hν hS hf hQ).2
  obtain ⟨c,hc⟩ := (multiple_on_mesh hS (probe_pos hν hS hf) (ha.subseq hk) hw.1 hd
    (hl.1.comp hk.tendsto_atTop) hv).symm
  obtain ⟨C,hC⟩ := (Word.Estimates.of_lattice hν hS (ha.subseq hk) hw).separated
  refine ⟨c.val^2*C,fun u v hu => ?_⟩
  have he : windowPair Q 0 u.val v.val = c.val^2 * windowPair ρ 0 u.val v.val := by
    rw [hc]
    simpa only [windowPair,mixedMoment,Fin.prod_univ_two,Matrix.cons_val_zero,
      Matrix.cons_val_one] using!
        mixedMoment_map_smul ρ c.val ![componentTest 0 u.val,componentTest 0 v.val]
  have hb := hC u v hu
  rw [pair,he,mul_left_comm,mul_assoc (c.val^2)]
  exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {A : ConformalAction 2 V}
  {W : Bands A} {Δ : ℝ} {μ : Spectrum}

theorem Projection.cluster_spin (P : Projection W H Q Δ) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f) (hs : Scales Q Δ)
    (hl : 1/2 < Δ) (ha : Relations A) (hd : P.Dipoles μ) :
    Spectrum.SpinBound μ :=
  W.spin_bound ha (P.scalar (Word.Estimates.of_cluster hν hS hf hQ) hs hl) (P.carries hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Unitarity
