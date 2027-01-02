module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cone.Witness
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Echo.Actual
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Rim.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Cut.Atomic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Source.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Scaled
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Invert.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Disk.Arm
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Exterior
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Simultaneously obtain the physical data and all sufficiently late samples. The embedding used in the amplitude is the embedding of the original realization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cone

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Set Metric
open Equator.Loop.Time
open Light.Plane (nested_le)
open Planar.Recovery.Plane (space common)
open Planar.Recovery.Plane.Embedding (j)
open UniqueCFT.Entropy.Pulse (planeNet)
open Selection.Speed (spacing)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}

theorem records (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) :
    OnSource hν hS hp Q (Records Q) := by
  intro hP Δ hΔ hc τ ht hl hn U hu V hv ρ hρ x X r ha G K hD hY
  have he : ∀ n, ((spacing ∘ τ) n).val = (Real.exp (τ n))⁻¹ := fun n => Real.exp_neg (τ n)
  let : TopologicalSpace.SeparableSpace
      (Light.Plane.Hilbert hν (nested_le U hv) (ht.mono_left hu)) :=
    Recovery.Plane.Physical.separable hν hS ha hl hn hu hv ht he
  let q := Rigid.Special.Axis.MagneticNet.Disk.source hν hS ha hl hn hu hv ht he K
  have hf := q.pairs.exterior (nested_le U hv) (ht.mono_left hu) q.unit q.planar q.outer
  have hm := scaled hν hS p Q τ ht hl hn U hu V hv K hD hY
  have hs := Corner.circles hν hS hp hP Δ hΔ hc τ ht hl hn U hu V hv ρ hρ x X r K hD hY
  have hr := Input.slit hν hS hp hP Δ hΔ hc τ ht hl hn U hu V hv ρ hρ x X r K hD hY
  have hdim := prepare_dimension hν hS hp hP hΔ
  have hf' := (Rigid.Special.Interior.system hν hS hp hP hΔ hc).covariance
  have h := Sphere.calibrate hν hS hp hP hΔ
  let J := j r hν hS ha hl hn hu (nested_le U hv) ht he
  let d : Scalar.Law Q _ Δ :=
    ⟨h.2.1,h.2.2,hΔ,hf',common hν hS ha hl hn,tilt_preserving hν hS hp hP⟩
  refine ⟨inferInstance,J,_,d,hdim,witness r hν hS ha hl hn hu hv ht he hp hP hc d K hD hY
    q hm (Rim.power q hν (ht.mono_left hu) (nested_le U hv) hs hm) hf,?_⟩
  have hi := Strong.narrow hν hS hp hP Δ hΔ hc τ ht hl hn U hu V hv ρ hρ x X r K hD hY
  obtain ⟨hR,hy⟩ := Read.Cut.atomic hν hS hp hP Δ hΔ hc τ ht hl hn U hu V hv ρ hρ x X r K hD hY
  have ho := Reading.eventually_ordinary q hf (fun _ => Sphere.vector_norm ..) hi
    (by linarith only [hdim.2])
  have hdec := Removal.decays hν hS hp hP Δ hΔ hc τ ht hl hn U hu V hv ρ hρ x X r K hD hY
  obtain ⟨_,hg⟩ := Rigid.Growth.of_twist hν Current.bounded_twist
  obtain ⟨ha',-⟩ := hg.calibrated hν hS hp hP hΔ
  have hδ : Δ ∈ Ioc (1/2:ℝ) 1 := ⟨by linarith only [ha',hg.gap],hdim.2.le⟩
  have hh := Collar.frame r hν hS ha hl hn hu hv ht he hp hP hc K hD hY d hdim hδ hs
  have m : Seamless (planeNet G.net) := ⟨q.planar,q.circles⟩
  have hact := Arc.physical r hν hS ha hl hn hu hv ht he hp hP K hD hY hs d hdim
  have hf₀ := Disk.physical_reflections r hν hS ha hl hn hu hv ht he hp hΔ hf' K hD hY hs
  filter_upwards [ho,hy,hdec,eventually_ge_atTop 1] with T h₀ h₁ h₂ hT
  have hpos := zero_lt_one.trans_le hT
  have hw := (spherical_reads h.2.1 h.1 hpos.le).exp_mem hdim h.2.2
    (Upper.spherical (3-Δ) hpos.le) hpos
  have hgrid := Collar.grid r hν hS ha hl hn hu hv ht he hΔ hf' hp hP K hD hY hs h.2.1 hdim h.2.2 hT h.1 hw
  rw [spherical_source hν hS ha hl hn h.2.1 h.2.2 h.1 hw] at hgrid
  refine ⟨hT,fun z hz t ht' => ?_⟩
  have hp' := orbit_pos hz
  refine ⟨Arc.record hν hS hp hP hn hδ.1 hact ?_,hδ.1,hf₀,?_⟩
  · exact ⟨hh,⟨m,hs,hp',h₁,hR⟩,hr,Sphere.vector_norm ..,h₀ z hz,hgrid,
      Collar.uniform r hν hS ha hl hn hu hv ht he hΔ hf' hp hP K hD hY hs h.2.1 hdim h.2.2 hT
        hδ.1 m hs hr q.unit hgrid _ hp',h₂ z hz,hz,ht',fun _ _ => Target.pairs q hm hp'⟩
  unfold Table.net
  rw [Scalar.position hp',smul_zero]
  exact Quest.physical r hν hS ha hl hn hu hv ht he hp K hD hY d (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cone
end
