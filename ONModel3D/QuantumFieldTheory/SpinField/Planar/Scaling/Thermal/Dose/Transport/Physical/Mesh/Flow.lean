module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Mesh.Sample
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.System
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Cluster
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Mesh.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Plane.Eliminate

/-! Uniform elimination of centered packets. The thermal meter and
the packet are read on a single realizing grid. The charged contour
and the signed source tests use the same closed subspace there. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transport

open Critical NonGaussian MeasureTheory Filter
open Equator.Rigid (Measured)
open Equator.Rigid.Special.Axis.Purity.Insert (Grid Column)
open Equator.Rigid.Special.Axis.Purity (frame)
open Equator.Rigid.Special.Radial
open Equator.Loop.Time.Light.Plane (Hilbert nested_le)
open Planar.Recovery.Plane (Realization exists_realization)
open Planar.Recovery.Strong.Mesh (field)
open Thermal.Dose.Transport.Physical (fiber motion realizes)
open Thermal.Dose.Transport.Physical.Mesh (Surface surface at_log)
open Thermal.Exclusion.Delete.Exterior (System)
open Selection.Network.Eliminate.Origin.Cap
open scoped Topology

local notation "Ξ" => Planar.Recovery.Block.Coupling.Space

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2}

def ChargedGrid (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (Q : FieldLaw 2) : Prop :=
  ∀ {N : ℕ → ℕ} (hr : Uniqueness.Realizes ν S p N Q) {a : ℕ → Spacing}
    (ha : Vanishing a) (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (a i)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (he : ∀ i, (a i).val = (Real.exp (Real.log (N i)))⁻¹)
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hu : (U : Filter ℕ) ≤ atTop) (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {ρ : Measure Ξ} [IsProbabilityMeasure ρ] {π : ℕ → Ξ → SpinConfiguration 2} {Y : Ξ → Field 2}
    (c : Realization ρ ν.toMeasure Q π Y (fun i => field S (probeUnit ν S p) (a i)))
    (d : Surface c hν hS ha hl hn hu hW (log_top hr) he),
  let g : Grid hν U (fun i => Real.log (N i)) := ⟨S,p,Q,a,hS,hp,ha,hl,he,log_top hr,hu⟩
  ∀ K : Column g, ∃ (I : Submodule ℂ (Hilbert hν (nested_le U hW) g.tends))
    (hI : IsClosed (I : Set (Hilbert hν (nested_le U hW) g.tends))),
    Forecast.Charged g c hn hW d I hI (log_ratio hr) K ∧
      ∀ {k B}, System (frame hν hW g.tends (realizes hν hu hW (log_top hr) d.heated I hI))
        (motion d.stage d.heated I hI) N k B →
        d.Separation c hν hS ha hl hn hu hW (log_top hr) he I hI hr

set_option maxHeartbeats 1500000 in
theorem flow_of_charged (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hw : Measured ν S p)
    (h : ∀ Q ∈ clusterLaws ν S p, ChargedGrid hν hS hp Q) :
    ∃ n C, 0 < C ∧ Thermal.Dose.Transport.Flow ν n C := by
  refine Thermal.Dose.Transport.Physical.Sample.flow_of_packets hν hS hp hw ?_
  intro N Q hr hd hscale v X hY hZ hz
  have ha := vanishing_reciprocal hr.strict hr.pos
  have hl := hr.limit.1
  have hn := (cluster_competes hν hS hp hr.cluster).1
  have he (i : ℕ) : (reciprocal (N i) (hr.pos i)).val = (Real.exp (Real.log (N i)))⁻¹ := by
    rw [Real.exp_log (Nat.cast_pos.mpr (hr.pos i))]
    rfl
  obtain ⟨ρ,hρ,π,Y,c⟩ := exists_realization hS hl
  obtain ⟨U,W,hu,hW⟩ := grids
  obtain ⟨d⟩ := surface c hν hS ha hl hn hu hW (log_top hr) he hp hw
  obtain ⟨_,hΔ,hc⟩ := hw.primary hν hS hp hr.cluster
  have s := Equator.Rigid.Special.Interior.system hν hS hp hr.cluster hΔ hc
  obtain ⟨T,hT,hspin⟩ := Traction.exists_stress_of_scales hν hS hp hr.cluster hΔ s
  obtain ⟨Z,b,M,δ,ht⟩ := Traction.exists_templates_of_scales hν hS hp hr.cluster hΔ s hT
  let g : Grid hν U (fun i => Real.log (N i)) :=
    ⟨S,p,Q,fun i => reciprocal (N i) (hr.pos i),hS,hp,ha,hl,he,log_top hr,hu⟩
  let K : Column g := ⟨Equator.Law.dimension p Q,hΔ,s,T,hT,hspin,Z,b,M,δ,ht⟩
  obtain ⟨I,hI,hcharge,hsep⟩ := h Q hr.cluster hr ha hl hn he hu hW c d K
  obtain ⟨A,_,hs⟩ := Forecast.system_of_charged g c hn hW d I hI (log_ratio hr) K hcharge
  obtain ⟨k,hk⟩ := hs.exists
  exact d.packet c hν hS ha hl hn hu hW (log_top hr) he I hI hp hw hr rfl hk
    (hsep hk) hd hscale hY hZ hz

theorem samples_of_grids (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hw : Measured ν S p)
    (h : ∀ Q ∈ clusterLaws ν S p, ChargedGrid hν hS hp Q) (hQ : Q ∈ clusterLaws ν S p) :
    ∃ M ≥ (0:ℝ), ∀ᶠ m in atTop, Samples hν hS p Q M m :=
  samples_of_charged hν hS hp hw hQ (flow_of_charged hν hS hp hw h) (h Q hQ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transport
