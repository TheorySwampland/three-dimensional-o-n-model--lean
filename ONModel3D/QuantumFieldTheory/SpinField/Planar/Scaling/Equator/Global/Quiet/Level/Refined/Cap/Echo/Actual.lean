module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Input.Disk

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Removal.Result

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Input.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Input.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Input.Slit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Select.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Cut.Atomic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Source.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Scaled
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Invert.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Disk.Arm
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Exterior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Collar.Sample
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Echo.Sample

/-! A physical realization supplies both chart reflection and the polar action
for the very embedding used by the compact probes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Echo


open Critical Critical.Interaction Filter MeasureTheory NonGaussian Set Metric
open Equator.Loop.Time
open Light.Plane (nested_le)
open Planar.Recovery.Plane (space common)
open Planar.Recovery.Plane.Embedding (j)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Selection.Speed (spacing)
open Loop (patch)
open Loop.Ratio (radius)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {c Δ T t : ℝ} {G : Ground H} {x : H} {z : ℝ × ℝ}
    {J : space Q →ₗᵢ[ℂ] H} {d : Scalar.Law Q c Δ}

def Records (Q : FieldLaw 2) (G : Ground H) (ξ : ℝ → H) (_ : ℝ → ℝ) (Δ : ℝ) : Prop :=
  TopologicalSpace.SeparableSpace H ∧ ∃ (J : space Q →ₗᵢ[ℂ] H) (c : ℝ)
    (d : Scalar.Law Q c Δ) (hΔ : Δ ∈ Ioo (0:ℝ) 1),
    ∀ᶠ T in atTop, ∃ hT : 1 ≤ T, ∀ z ∈ patch, ∀ t ∈ Ioo (1:ℝ) 2,
      Sample G J d hΔ hT (ξ T) z t

theorem records (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) :
    OnSource hν hS hp Q (Records Q) := by
  intro hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r ha G K hD hY
  let q := Rigid.Special.Axis.MagneticNet.Disk.source hν hS ha hl hn hu hW ht
    (fun n => Real.exp_neg (τ n)) K
  let : TopologicalSpace.SeparableSpace
      (Light.Plane.Hilbert hν (Light.Plane.nested_le U hW) (ht.mono_left hu)) :=
    Recovery.Plane.Physical.separable hν hS ha hl hn hu hW ht fun n => Real.exp_neg (τ n)
  refine ⟨inferInstance,?_⟩
  have hstep : ∀ n, ((spacing ∘ τ) n).val = (Real.exp (τ n))⁻¹ := fun n => Real.exp_neg (τ n)
  have hs := Corner.circles hν hS hp hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY
  have hi := Strong.narrow hν hS hp hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY
  obtain ⟨hv,hy⟩ := Read.Cut.atomic hν hS hp hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY
  have hf := q.pairs.exterior (Light.Plane.nested_le U hW) (ht.mono_left hu)
    q.unit q.planar q.outer
  have ho := Reading.eventually_ordinary q hf (fun _ => Sphere.vector_norm ..) hi
    (by linarith only [(prepare_dimension hν hS hp hP hΔ).2])
  have hr := Input.slit hν hS hp hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY
  have hdec := Removal.decays hν hS hp hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY
  have hf' := (Rigid.Special.Interior.system hν hS hp hP hΔ hc).covariance
  have hdim := prepare_dimension hν hS hp hP hΔ
  have h := Sphere.calibrate hν hS hp hP hΔ
  obtain ⟨_,hg⟩ := Rigid.Growth.of_twist hν Current.bounded_twist
  obtain ⟨ha',-⟩ := hg.calibrated hν hS hp hP hΔ
  have hδ : Δ ∈ Ioc (1/2:ℝ) 1 := ⟨by linarith only [ha',hg.gap],hdim.2.le⟩
  let J := j r hν hS ha hl hn hu (nested_le U hW) ht hstep
  let d : Scalar.Law Q _ Δ :=
    ⟨h.2.1,h.2.2,hΔ,hf',common hν hS ha hl hn,tilt_preserving hν hS hp hP⟩
  have hh := Collar.frame r hν hS ha hl hn hu hW ht hstep hp hP hc K hD hY d hdim hδ hs
  have hm := scaled hν hS p Q τ ht hl hn U hu W hW K hD hY
  have m : Seamless (planeNet G.net) := ⟨q.planar,q.circles⟩
  have hact := Arc.physical r hν hS ha hl hn hu hW ht hstep hp hP K hD hY hs d hdim
  refine ⟨J,_,d,hdim,?_⟩
  filter_upwards [ho,hy,hdec,eventually_ge_atTop 1] with T h₀ h₁ h₂ hT
  have hpos := zero_lt_one.trans_le hT
  have hw := (spherical_reads h.2.1 h.1 hpos.le).exp_mem hdim h.2.2
    (Upper.spherical (3-Δ) hpos.le) hpos
  have hgrid := Collar.grid r hν hS ha hl hn hu hW ht hstep hΔ hf' hp hP K hD hY hs h.2.1 hdim h.2.2 hT h.1 hw
  rw [spherical_source hν hS ha hl hn h.2.1 h.2.2 h.1 hw] at hgrid
  refine ⟨hT,fun z hz t ht' => ?_⟩
  have hp' := orbit_pos hz
  refine ⟨Arc.record hν hS hp hP hn hδ.1 hact ?_,hδ.1,
    Disk.physical_reflections r hν hS ha hl hn hu hW ht hstep hp hΔ hf' K hD hY hs,?_⟩
  · exact ⟨hh,⟨m,hs,hp',h₁,hv⟩,hr,Sphere.vector_norm ..,h₀ z hz,hgrid,
      Collar.uniform r hν hS ha hl hn hu hW ht hstep hΔ hf' hp hP K hD hY hs h.2.1 hdim h.2.2 hT
        hδ.1 m hs hr q.unit hgrid _ hp',h₂ z hz,hz,ht',fun _ _ => Target.pairs q hm hp'⟩
  unfold Table.net
  rw [Scalar.position hp',smul_zero]
  exact Quest.physical r hν hS ha hl hn hu hW ht hstep hp K hD hY d (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Echo
end
