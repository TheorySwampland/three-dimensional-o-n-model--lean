module
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Fan.Window
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Kernel

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Quest.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Quest.Physical

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Reservoir.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Norm.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Norm.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Supply.Physical
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Disk.Arm
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Physics.Scale
import Mathlib.Tactic.Linarith

/-! Retain the common realization of the disk charts, their paired
angular probes, and their determination of centered magnetic rows. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Input

open Cap.Norm (bounds source)
open Critical Critical.Interaction Filter MeasureTheory NonGaussian Set
open Equator.Loop.Time
open Light.Plane (nested_le)
open Planar.Recovery.Plane (space common)
open Planar.Recovery.Plane.Embedding (j j_vacuum)
open Planar.Recovery.Plane.Cone.Physical (translation_vacuum)
open Rigid.Special.Axis
open UniqueCFT.Geometry.Pulse (plane)
open UniqueCFT.Modular.Table (translation)
open UniqueCFT.Entropy.Pulse (planeNet planeNet_open)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Modular.Inclusion (Ground)
open Level.Even.Sign (shift_vacuum embedded image keeps)
open Selection.Speed (spacing)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}

open UniqueCFT.Modular (Cyclic)
open Metric

def Setup (Q : FieldLaw 2) (G : Ground H) (ξ : ℝ → H) (_ : ℝ → ℝ) (Δ : ℝ) : Prop :=
  ∃ (U : Motion H) (J : space Q →ₗᵢ[ℂ] H) (c : ℝ)
      (d : Scalar.Law Q c Δ) (k : Keeps Q Level.Even.Sign.antipode),
    let K := Scalar.generated (Scalar.generators J c)
    ∃ w : Scalar.Placement G J U d k, Cross.Full w.half ∧
    (∀ T, 1 ≤ T → ξ T ∈ K) ∧
    (∀ R : ℝ, 0 < R → ∀ (u : Cyclic (planeNet G.net (ball 0 R)) G.vacuum)
      (v : Cyclic (planeNet G.net (ball 0 R)).commutant G.vacuum), Quest.Complete u v K) ∧
    ∀ s : ℝ, 0 < s →
      Gap.Sector (placed (planeNet G.net) s) G.vacuum U K (2*Δ) ∧
      Reservoir.Charts (placed (planeNet G.net) s) G.vacuum U K (2*Δ)

theorem setup (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) :
    OnSource hν hS hp Q (Setup Q) := by
  intro hP Δ hd hc t ht hl hn U hu W hW ρ hρ x X r ha G K hD hY
  have he : ∀ n, ((spacing ∘ t) n).val = (Real.exp (t n))⁻¹ := fun n => Real.exp_neg (t n)
  have hC := Corner.circles hν hS hp hP Δ hd hc t ht hl hn U hu W hW ρ hρ x X r K hD hY
  have hf := (Rigid.Special.Interior.system hν hS hp hP hd hc).covariance
  have hΔ := prepare_dimension hν hS hp hP hd
  have h := Sphere.calibrate hν hS hp hP hd
  obtain ⟨_,hg⟩ := Rigid.Growth.of_twist hν Current.bounded_twist
  obtain ⟨ha',-⟩ := hg.calibrated hν hS hp hP hd
  have hδ : Δ ∈ Ioc (1/2:ℝ) 1 := ⟨by linarith only [ha',hg.gap],hΔ.2.le⟩
  let J := j r hν hS ha hl hn hu (nested_le U hW) ht he
  let V := Level.Even.Sign.shift hν hW (ht.mono_left hu)
  let T₀ := Planar.Recovery.Plane.Cone.Physical.translation hν hW (ht.mono_left hu)
  have g := Trace.actual_grid hν hS ha hl hn hu hW ht he
  have d : Scalar.Law Q _ Δ :=
    ⟨h.2.1,h.2.2,hd,hf,common hν hS ha hl hn,tilt_preserving hν hS hp hP⟩
  have w : Scalar.Placement G J V d (keeps hν hS hl) := by
    refine ⟨j_vacuum r hν hS ha hl hn hu (nested_le U hW) ht he,
      angleReach r hν hS ha hl hn hu hW ht he hp hP,
      embedded r hν hS ha hl hn hu hW ht he,
      (Disk.physical_reflections r hν hS ha hl hn hu hW ht he hp hd hf K hD hY hC).covers,
      ?_,fun s hs => Disk.physical_dilation r hν hS ha hl hn hu hW ht he hp hd hc K hD hY hs⟩
    intro w R
    exact ⟨translation T₀ (plane w),translation_vacuum hν hW (ht.mono_left hu) _,
      Disk.shift_circle g.covariant _ _,Disk.translated r hν hS ha hl hn hu hW ht he hf w⟩
  have hv : ∀ E, conjugate V (planeNet G.net E) = planeNet G.net E := by
    intro E
    have hi : planeNet G.net E = Light.Plane.localNet hν (nested_le U hW) (ht.mono_left hu)
        (interior E) :=
      (planeNet_open G.net (isOpen_interior (s := E))).symm.trans (g.plane isOpen_interior)
    rw [hi]
    exact Level.Even.Sign.image hν hW (ht.mono_left hu) _
  let q := MagneticNet.Disk.source hν hS ha hl hn hu hW ht he K
  have m : Seamless (planeNet G.net) := ⟨q.planar,q.circles⟩
  have hd' : 1 < 2*Δ := by linarith only [hδ.1]
  have hb := bounds hν hS hp hP d (keeps hν hS hl) (by linarith only [hδ.1])
  have hf' := shift_vacuum hν hW (ht.mono_left hu)
  obtain ⟨_,_,hm',-,-⟩ := Equator.Magnetic.reconstructs hν hS hp hP
  have hact : Fan.Acts (G.net.cut 0) J hm'.1 (Real.sqrt (Rigid.line Q 1))⁻¹ := by
    intro ψ Y hY hs
    exact RayReading.action r hν hS ha hl hn hu hW ht he hp hP K hY hs
  have hh := Cross.half hν hS hp hP hn d hΔ w hact
  refine ⟨V,J,_,d,_,w,hh,?_,?_,fun s hs => ?_⟩
  · intro T hT
    have hT₀ := zero_lt_one.trans_le hT
    have hupp := Upper.spherical (3-Δ) hT₀.le
    have hs := spherical_reads h.2.1 h.1 hT₀.le
    have hw := hs.exp_mem hΔ h.2.2 hupp hT₀
    have hj := source J d h.1 hupp hs hw
    rw [spherical_source hν hS ha hl hn h.2.1 h.2.2 h.1 hw] at hj
    exact hj
  · intro R hR u v z hz
    exact Cross.uniqueness w hh 0 hR u v (Quest.physical r hν hS ha hl hn hu hW ht he hp K hD hY d hR u v) hz
  refine ⟨w.sector hs (m.placed hs) q.unit hf' hv hd' (by linarith only [hδ.2]) hb,
    m.placed hs,q.unit,hf',fun _ => hv _,hd',fun p R hR => ?_⟩
  exact ⟨Q,_,Δ,keeps hν hS hl,d,_,rfl,w.path hs p hR hb⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Input
