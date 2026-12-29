module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Box
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Unit.Limit
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace

/-! The physical chain and the magnetic visits have exactly the same
mesh. A nontrivial joint visit identifies the box law on the entire
probe visit, including every shifted fixed-depth restart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain

open Critical Filter MeasureTheory NonGaussian Real Reference
open Meet.Restart (approach joint boxUnit Regular)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {c : Spacing} {m L : ℕ}

theorem radius_top (hm : 0 < m) (L : ℕ) : Tendsto (radius m L) atTop atTop := by
  apply StrictMono.tendsto_atTop
  apply strictMono_nat_of_lt_succ
  intro n
  rw [radius,Recovery.Layer.Band.Tree.combine]
  exact lt_add_of_pos_left _ (Nat.mul_pos hm (width_pos _))

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hc : (joint hν S p Q c).NeBot)
include hν hS hp hQ hc

theorem joint_eq : joint hν S p Q c = approach ν S p Q := by
  obtain ⟨d,hd⟩ := Recovery.Letter.Unit.reference hν hS hp hQ
  have hw : Tendsto width (approach ν S p Q) atTop :=
    (tendsto_atTop_mono (fun i => show i ≤ width i by unfold width; omega)
      tendsto_id).mono_left inf_le_left
  have hb : Tendsto (fun n => law ν S (boxUnit hν) (Meet.Restart.mesh n)) (approach ν S p Q)
      (𝓝 (Q.map (fun ω => d.val • ω))) :=
    (hd.on_mesh hν hS hp width_pos hw Meet.Restart.along).1.1
  have ht : Tendsto (fun n => law ν S (boxUnit hν) (Meet.Restart.mesh n)) (joint hν S p Q c)
      (𝓝 (Q.map (fun ω => c.val • ω))) := tendsto_comap.mono_left inf_le_right
  have := OrderedPhase.fieldLaw_t2Space 2
  rw [tendsto_nhds_unique (hb.mono_left (show joint hν S p Q c ≤ approach ν S p Q
    from inf_le_left)) ht] at hb
  exact inf_eq_left.mpr (tendsto_iff_comap.mp hb)

abbrev axis (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (p : RealTest) (Q : FieldLaw 2) (m L : ℕ) :=
  visit ν S p Q (log (width L)) (log (width m))

theorem on_axis (hm : 0 < m) (L : ℕ) :
    Tendsto (radius m L) (axis ν S p Q m L) (joint hν S p Q c) := by
  rw [joint_eq hν hS hp hQ hc]
  refine tendsto_inf.mpr ⟨(radius_top hm L).mono_left inf_le_left,tendsto_comap_iff.mpr ?_⟩
  simp only [Function.comp_def,← physical]
  exact tendsto_comap.mono_left inf_le_right

theorem initial_limit {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {U : Reader A} (hu : Regular U) (hm : 0 < m) (L : ℕ) (V : Finset Site) (v : ↥V → A) :
    Tendsto (fun n => entries (initial ν S (boxUnit hν) U m L n) V v) (axis ν S p Q m L)
      (𝓝 (entries (U.sensor.draw (Q.map (fun ω => c.val • ω))) V v)) := by
  have ht := tendsto_comap_iff.mp (tendsto_inf.mp (on_axis hν hS hp hQ hc hm L)).2
  simp only [initial,physical]
  exact hu.weak ht V v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain
end
